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
def q11EdgeS000G039082F03U : Rat := ((29547382563734969636301 : Rat) / 5004592084224422245000)
def q11EdgeS000G039082F03LogArgument : Rat := ((873168223112115770476511918805210424216962601 : Rat) / 25045941929481746637651382504050840025000000)
def q11EdgeS000G039082F03AtanArgument : Rat := ((29547382563734969636301 : Rat) / 346996749850000000000)
theorem q11EdgeS000G039082F03U_exact : q11EdgeS000G039082X + frequencyEdge 3 = q11EdgeS000G039082F03U := by
  have hBridge1 : q11EdgeS000G039082X = N3.frac (12031310268949491778801) (5004592084224422245000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031310268949491778801 : Int) * 2 + (7 : Int) * 5004592084224422245000) * (5004592084224422245000 : Int) = (29547382563734969636301 : Int) * 5004592084224422245000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G039082X + frequencyEdge 3) = N3.frac (29547382563734969636301) (5004592084224422245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G039082F03U = N3.frac (29547382563734969636301) (5004592084224422245000) := rfl
  have hInt9 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29547382563734969636301 : Int) * 5004592084224422245000 = (29547382563734969636301 : Int) * 5004592084224422245000 := rfl
  have hBridge12 : (q11EdgeS000G039082X + frequencyEdge 3) = q11EdgeS000G039082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G039082F03LogArgument_exact : q11EdgeS000G039082F03U ^ 2 + q11EdgeS000G039082Y ^ 2 = q11EdgeS000G039082F03LogArgument := by
  have hBridge1 : q11EdgeS000G039082F03U = N3.frac (29547382563734969636301) (5004592084224422245000) := rfl
  have hInt2 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29547382563734969636301 : Int) * (29547382563734969636301 : Int) * (25045941929481746637651382504050840025000000 : Int) = (873047816367709307001489418805210424216962601 : Int) * 5004592084224422245000 * 5004592084224422245000 := rfl
  have hBridge6 : (q11EdgeS000G039082F03U * q11EdgeS000G039082F03U) = N3.frac (873047816367709307001489418805210424216962601) (25045941929481746637651382504050840025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F03U ^ 2) = (q11EdgeS000G039082F03U * q11EdgeS000G039082F03U) := pow_two q11EdgeS000G039082F03U
  have hBridge8 : (q11EdgeS000G039082F03U ^ 2) = N3.frac (873047816367709307001489418805210424216962601) (25045941929481746637651382504050840025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((873047816367709307001489418805210424216962601 : Int) * 1001837677179269865506055300162033601 + (4816269776258539000900000000000000 : Int) * 25045941929481746637651382504050840025000000) * (25045941929481746637651382504050840025000000 : Int) = (873168223112115770476511918805210424216962601 : Int) * 25045941929481746637651382504050840025000000 * 1001837677179269865506055300162033601 := rfl
  have hBridge21 : ((q11EdgeS000G039082F03U ^ 2) + (q11EdgeS000G039082Y ^ 2)) = N3.frac (873168223112115770476511918805210424216962601) (25045941929481746637651382504050840025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G039082F03LogArgument = N3.frac (873168223112115770476511918805210424216962601) (25045941929481746637651382504050840025000000) := rfl
  have hInt23 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (873168223112115770476511918805210424216962601 : Int) * 25045941929481746637651382504050840025000000 = (873168223112115770476511918805210424216962601 : Int) * 25045941929481746637651382504050840025000000 := rfl
  have hBridge26 : ((q11EdgeS000G039082F03U ^ 2) + (q11EdgeS000G039082Y ^ 2)) = q11EdgeS000G039082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G039082F03AtanArgument_exact : q11EdgeS000G039082F03U / q11EdgeS000G039082Y = q11EdgeS000G039082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G039082F03U = N3.frac (29547382563734969636301) (5004592084224422245000) := rfl
  have hBridge2 : q11EdgeS000G039082Y = N3.frac (69399349970000000) (1000918416844884449) := rfl
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (69399349970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29547382563734969636301 : Int) * 1000918416844884449 * (346996749850000000000 : Int) = (29547382563734969636301 : Int) * 5004592084224422245000 * (69399349970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G039082F03U / q11EdgeS000G039082Y) = N3.frac (29547382563734969636301) (346996749850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G039082F03AtanArgument = N3.frac (29547382563734969636301) (346996749850000000000) := rfl
  have hInt10 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29547382563734969636301 : Int) * 346996749850000000000 = (29547382563734969636301 : Int) * 346996749850000000000 := rfl
  have hBridge13 : (q11EdgeS000G039082F03U / q11EdgeS000G039082Y) = q11EdgeS000G039082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G039082F03LogK : Int := 5
def q11EdgeS000G039082F03LogDown : Rat := ((1197871965919 : Rat) / 1099511627776)
def q11EdgeS000G039082F03LogUp : Rat := ((37433498935 : Rat) / 34359738368)
def q11EdgeS000G039082F03LogY : Rat := ((98360338143 : Rat) / 2297383593695)
theorem q11EdgeS000G039082F03LogK_exact : logRed q11EdgeS000G039082F03LogArgument = q11EdgeS000G039082F03LogK := by
  have hBridge1 : q11EdgeS000G039082F03LogArgument = N3.frac (873168223112115770476511918805210424216962601) (25045941929481746637651382504050840025000000) := rfl
  have hInt2 : (25045941929481746637651382504050840025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10056253312750356448023009502680728930797401 : Int) * 873168223112115770476511918805210424216962601 + (-350587766312897853919633971998160885399535085 : Int) * 25045941929481746637651382504050840025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G039082F03LogArgument.num = (873168223112115770476511918805210424216962601 : Int) ∧ q11EdgeS000G039082F03LogArgument.den = (25045941929481746637651382504050840025000000 : Nat) := N3.canonical hInt2 (10056253312750356448023009502680728930797401) (-350587766312897853919633971998160885399535085) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 873168223112115770476511918805210424216962601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (873168223112115770476511918805210424216962601 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 873168223112115770476511918805210424216962601 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25045941929481746637651382504050840025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25045941929481746637651382504050840025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25045941929481746637651382504050840025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (801470141743415892404844240129626880800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (873168223112115770476511918805210424216962601 : Int) * 1 * (801470141743415892404844240129626880800000000 : Int) = (873168223112115770476511918805210424216962601 : Int) * 25045941929481746637651382504050840025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G039082F03LogArgument / pow2z (5 : Int)) = N3.frac (873168223112115770476511918805210424216962601) (801470141743415892404844240129626880800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (801470141743415892404844240129626880800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 801470141743415892404844240129626880799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (873168223112115770476511918805210424216962601 : Int) * 3 ≤ (4 : Int) * 801470141743415892404844240129626880800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 586375897637316258189841204102876250549112197 rfl
  have hBridge42 : (q11EdgeS000G039082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (801470141743415892404844240129626880800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 801470141743415892404844240129626880799999999 rfl
  have hInt45 : (2 : Int) * 801470141743415892404844240129626880800000000 ≤ (873168223112115770476511918805210424216962601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016564385849515526619847276156377511050887803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G039082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G039082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G039082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 873168223112115770476511918805210424216962601 : Int) - (Nat.log2 25045941929481746637651382504050840025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G039082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G039082F03LogDown_exact : rdn (q11EdgeS000G039082F03LogArgument / pow2z q11EdgeS000G039082F03LogK) = q11EdgeS000G039082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G039082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G039082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G039082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F03LogArgument = N3.frac (873168223112115770476511918805210424216962601) (25045941929481746637651382504050840025000000) := rfl
  have hInt10 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (801470141743415892404844240129626880800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (873168223112115770476511918805210424216962601 : Int) * 1 * (801470141743415892404844240129626880800000000 : Int) = (873168223112115770476511918805210424216962601 : Int) * 25045941929481746637651382504050840025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F03LogArgument / pow2z q11EdgeS000G039082F03LogK) = N3.frac (873168223112115770476511918805210424216962601) (801470141743415892404844240129626880800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (801470141743415892404844240129626880800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1197871965919 : Int) * 801470141743415892404844240129626880800000000 ≤ (873168223112115770476511918805210424216962601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 714774234571472457122195501152164160824805376 rfl
  have hInt18 : (873168223112115770476511918805210424216962601 : Int) * 1099511627776 < ((1197871965919 : Int)+1) * 801470141743415892404844240129626880800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86695907171943435282648738977462719975194623 rfl
  have hBridge19 : (rdn (q11EdgeS000G039082F03LogArgument / pow2z q11EdgeS000G039082F03LogK)) = N3.frac (1197871965919) 1099511627776 := root129_rdn_cert (1197871965919 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G039082F03LogDown = N3.frac (1197871965919) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197871965919 : Int) * 1099511627776 = (1197871965919 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G039082F03LogArgument / pow2z q11EdgeS000G039082F03LogK)) = q11EdgeS000G039082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G039082F03LogUp_exact : rup (q11EdgeS000G039082F03LogArgument / pow2z q11EdgeS000G039082F03LogK) = q11EdgeS000G039082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G039082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G039082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G039082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F03LogArgument = N3.frac (873168223112115770476511918805210424216962601) (25045941929481746637651382504050840025000000) := rfl
  have hInt10 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (801470141743415892404844240129626880800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (873168223112115770476511918805210424216962601 : Int) * 1 * (801470141743415892404844240129626880800000000 : Int) = (873168223112115770476511918805210424216962601 : Int) * 25045941929481746637651382504050840025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F03LogArgument / pow2z q11EdgeS000G039082F03LogK) = N3.frac (873168223112115770476511918805210424216962601) (801470141743415892404844240129626880800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (801470141743415892404844240129626880800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1197871965920 : Int)-1) * 801470141743415892404844240129626880800000000 < (873168223112115770476511918805210424216962601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 714774234571472457122195501152164160824805375 rfl
  have hInt18 : (873168223112115770476511918805210424216962601 : Int) * 1099511627776 ≤ (1197871965920 : Int) * 801470141743415892404844240129626880800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86695907171943435282648738977462719975194624 rfl
  have hBridge19 : (rup (q11EdgeS000G039082F03LogArgument / pow2z q11EdgeS000G039082F03LogK)) = N3.frac (1197871965920) 1099511627776 := root129_rup_cert (1197871965920 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G039082F03LogUp = N3.frac (37433498935) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197871965920 : Int) * 34359738368 = (37433498935 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G039082F03LogArgument / pow2z q11EdgeS000G039082F03LogK)) = q11EdgeS000G039082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G039082F03LogY_exact : logCoordinate q11EdgeS000G039082F03LogDown = q11EdgeS000G039082F03LogY := by
  have hBridge1 : q11EdgeS000G039082F03LogDown = N3.frac (1197871965919) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1197871965919 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (98360338143 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G039082F03LogDown - (1 : Rat)) = N3.frac (98360338143) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1197871965919 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2297383593695 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G039082F03LogDown + (1 : Rat)) = N3.frac (2297383593695) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2297383593695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2297383593695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98360338143 : Int) * 1099511627776 * (2297383593695 : Int) = (98360338143 : Int) * 1099511627776 * (2297383593695 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G039082F03LogDown - (1 : Rat)) / (q11EdgeS000G039082F03LogDown + (1 : Rat))) = N3.frac (98360338143) (2297383593695) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G039082F03LogDown = ((q11EdgeS000G039082F03LogDown - (1 : Rat)) / (q11EdgeS000G039082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G039082F03LogDown = N3.frac (98360338143) (2297383593695) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G039082F03LogY = N3.frac (98360338143) (2297383593695) := rfl
  have hInt23 : (2297383593695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2297383593695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98360338143 : Int) * 2297383593695 = (98360338143 : Int) * 2297383593695 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G039082F03LogDown = q11EdgeS000G039082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G039082F03LogH0 : Rat := ((315566904495387673199796734654439670436814483405596488045908821809119658736103723227834768226254327000890977938706169187271068 : Rat) / 315373994100103232126548843245362895726161601339688548814315994030776811854781849264615488129770835248407427704838323017578125)
def q11EdgeS000G039082F03LogH1 : Rat := ((59818684698476266439680460659795820842819772022812043284607159604561350184921026409828679497064048621 : Rat) / 179258642155343018240822078053713323154885659149730369733171294176917122357335937365666180430277734375)
def q11EdgeS000G039082F03LogH2 : Rat := ((2267205471472504192900611278326969722261776566091935356463798930926244972768 : Rat) / 11321183169655227314787148922297263394849688204484842700575560409572815578125)
def q11EdgeS000G039082F03LogH3 : Rat := ((306864328646234555671437685239452436839031566862007 : Rat) / 2144987602602977936734678372402817622565074142098125)
def q11EdgeS000G039082F03LogH4 : Rat := ((58144757947444928987479316 : Rat) / 522519166281316331531549475)
def q11EdgeS000G039082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G039082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G039082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G039082F03LogP1 : Rat := ((9674756119605300688449 : Rat) / 5277971376578952843753025)
def q11EdgeS000G039082F03LogP2 : Rat := ((93600905973840215240180139662298833362025601 : Rat) / 27856981851986726451099719122114514578767196650625)
def q11EdgeS000G039082F03LogP3 : Rat := ((905565937871010969148625459929303612100184979713406144538462982849 : Rat) / 147028352852665289802430505484380044088956989668634320786695589734711890625)
def q11EdgeS000G039082F03LogP4 : Rat := ((8761129599123676892116071689875513118872323812787551378186467012177233247909801779411201 : Rat) / 776011437901917827882346658241183217120717139176321946896845429337303559988467261323230218312890625)
def q11EdgeS000G039082F03LogP5 : Rat := ((84761792203776927827719340449759881789373876101476321921549166288046562121271506076799460399221644199161917249 : Rat) / 4095766157144197819825309652537180463976124692723227906679428493906192361750413626813188157529491366862434126036861337890625)
def q11EdgeS000G039082F03LogP6 : Rat := ((820049667832203698587366322143099331262253446735354775661000880349013054362441689368234551888801585499243187194028832410642468156801 : Rat) / 21617336542567849461545622065653518614578081869524839175638658304322576225057995263244350123619375845165674142420737925968628620877468475761962890625)
theorem q11EdgeS000G039082F03LogH6_exact : hsum (q11EdgeS000G039082F03LogY ^ 2) 6 0 = q11EdgeS000G039082F03LogH6 := by
  have hBridge1 : q11EdgeS000G039082F03LogY = N3.frac (98360338143) (2297383593695) := rfl
  have hInt2 : (2297383593695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297383593695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5277971376578952843753025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98360338143 : Int) * (98360338143 : Int) * (5277971376578952843753025 : Int) = (9674756119605300688449 : Int) * 2297383593695 * 2297383593695 := rfl
  have hBridge6 : (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogY) = N3.frac (9674756119605300688449) (5277971376578952843753025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F03LogY ^ 2) = (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogY) := pow_two q11EdgeS000G039082F03LogY
  have hBridge8 : (q11EdgeS000G039082F03LogY ^ 2) = N3.frac (9674756119605300688449) (5277971376578952843753025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G039082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G039082F03LogH5_exact : hsum (q11EdgeS000G039082F03LogY ^ 2) 5 1 = q11EdgeS000G039082F03LogH5 := by
  have hBridge1 : q11EdgeS000G039082F03LogY = N3.frac (98360338143) (2297383593695) := rfl
  have hInt2 : (2297383593695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297383593695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5277971376578952843753025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98360338143 : Int) * (98360338143 : Int) * (5277971376578952843753025 : Int) = (9674756119605300688449 : Int) * 2297383593695 * 2297383593695 := rfl
  have hBridge6 : (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogY) = N3.frac (9674756119605300688449) (5277971376578952843753025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F03LogY ^ 2) = (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogY) := pow_two q11EdgeS000G039082F03LogY
  have hBridge8 : (q11EdgeS000G039082F03LogY ^ 2) = N3.frac (9674756119605300688449) (5277971376578952843753025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5277971376578952843753025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9674756119605300688449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5277971376578952843753025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G039082F03LogY ^ 2) * q11EdgeS000G039082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G039082F03LogY ^ 2) * q11EdgeS000G039082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G039082F03LogY ^ 2) * q11EdgeS000G039082F03LogH6)) = q11EdgeS000G039082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082F03LogY ^ 2) 5 0 q11EdgeS000G039082F03LogH6 q11EdgeS000G039082F03LogH5 q11EdgeS000G039082F03LogH6_exact hBridge32
theorem q11EdgeS000G039082F03LogH4_exact : hsum (q11EdgeS000G039082F03LogY ^ 2) 4 2 = q11EdgeS000G039082F03LogH4 := by
  have hBridge1 : q11EdgeS000G039082F03LogY = N3.frac (98360338143) (2297383593695) := rfl
  have hInt2 : (2297383593695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297383593695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5277971376578952843753025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98360338143 : Int) * (98360338143 : Int) * (5277971376578952843753025 : Int) = (9674756119605300688449 : Int) * 2297383593695 * 2297383593695 := rfl
  have hBridge6 : (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogY) = N3.frac (9674756119605300688449) (5277971376578952843753025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F03LogY ^ 2) = (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogY) := pow_two q11EdgeS000G039082F03LogY
  have hBridge8 : (q11EdgeS000G039082F03LogY ^ 2) = N3.frac (9674756119605300688449) (5277971376578952843753025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F03LogH4 = N3.frac (58144757947444928987479316) (522519166281316331531549475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5277971376578952843753025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58057685142368481281283275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9674756119605300688449 : Int) * (1 : Int) * (58057685142368481281283275 : Int) = (9674756119605300688449 : Int) * 5277971376578952843753025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G039082F03LogY ^ 2) * q11EdgeS000G039082F03LogH5) = N3.frac (9674756119605300688449) (58057685142368481281283275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58057685142368481281283275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (522519166281316331531549475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58057685142368481281283275 + (9674756119605300688449 : Int) * 9) * (522519166281316331531549475 : Int) = (58144757947444928987479316 : Int) * 9 * 58057685142368481281283275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G039082F03LogY ^ 2) * q11EdgeS000G039082F03LogH5)) = N3.frac (58144757947444928987479316) (522519166281316331531549475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (522519166281316331531549475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (522519166281316331531549475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58144757947444928987479316 : Int) * 522519166281316331531549475 = (58144757947444928987479316 : Int) * 522519166281316331531549475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G039082F03LogY ^ 2) * q11EdgeS000G039082F03LogH5)) = q11EdgeS000G039082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082F03LogY ^ 2) 4 1 q11EdgeS000G039082F03LogH5 q11EdgeS000G039082F03LogH4 q11EdgeS000G039082F03LogH5_exact hBridge32
theorem q11EdgeS000G039082F03LogH3_exact : hsum (q11EdgeS000G039082F03LogY ^ 2) 3 3 = q11EdgeS000G039082F03LogH3 := by
  have hBridge1 : q11EdgeS000G039082F03LogY = N3.frac (98360338143) (2297383593695) := rfl
  have hInt2 : (2297383593695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297383593695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5277971376578952843753025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98360338143 : Int) * (98360338143 : Int) * (5277971376578952843753025 : Int) = (9674756119605300688449 : Int) * 2297383593695 * 2297383593695 := rfl
  have hBridge6 : (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogY) = N3.frac (9674756119605300688449) (5277971376578952843753025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F03LogY ^ 2) = (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogY) := pow_two q11EdgeS000G039082F03LogY
  have hBridge8 : (q11EdgeS000G039082F03LogY ^ 2) = N3.frac (9674756119605300688449) (5277971376578952843753025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F03LogH3 = N3.frac (306864328646234555671437685239452436839031566862007) (2144987602602977936734678372402817622565074142098125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082F03LogH4 = N3.frac (58144757947444928987479316) (522519166281316331531549475) := rfl
  have hInt19 : (5277971376578952843753025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (522519166281316331531549475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (306426800371853990962096910343259660366439163156875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9674756119605300688449 : Int) * (58144757947444928987479316 : Int) * (306426800371853990962096910343259660366439163156875 : Int) = (62504039197223529905824985170396638941771957876 : Int) * 5277971376578952843753025 * 522519166281316331531549475 := rfl
  have hBridge23 : ((q11EdgeS000G039082F03LogY ^ 2) * q11EdgeS000G039082F03LogH4) = N3.frac (62504039197223529905824985170396638941771957876) (306426800371853990962096910343259660366439163156875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (306426800371853990962096910343259660366439163156875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2144987602602977936734678372402817622565074142098125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 306426800371853990962096910343259660366439163156875 + (62504039197223529905824985170396638941771957876 : Int) * 7) * (2144987602602977936734678372402817622565074142098125 : Int) = (306864328646234555671437685239452436839031566862007 : Int) * 7 * 306426800371853990962096910343259660366439163156875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G039082F03LogY ^ 2) * q11EdgeS000G039082F03LogH4)) = N3.frac (306864328646234555671437685239452436839031566862007) (2144987602602977936734678372402817622565074142098125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2144987602602977936734678372402817622565074142098125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2144987602602977936734678372402817622565074142098125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (306864328646234555671437685239452436839031566862007 : Int) * 2144987602602977936734678372402817622565074142098125 = (306864328646234555671437685239452436839031566862007 : Int) * 2144987602602977936734678372402817622565074142098125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G039082F03LogY ^ 2) * q11EdgeS000G039082F03LogH4)) = q11EdgeS000G039082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082F03LogY ^ 2) 3 2 q11EdgeS000G039082F03LogH4 q11EdgeS000G039082F03LogH3 q11EdgeS000G039082F03LogH4_exact hBridge32
theorem q11EdgeS000G039082F03LogH2_exact : hsum (q11EdgeS000G039082F03LogY ^ 2) 2 4 = q11EdgeS000G039082F03LogH2 := by
  have hBridge1 : q11EdgeS000G039082F03LogY = N3.frac (98360338143) (2297383593695) := rfl
  have hInt2 : (2297383593695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297383593695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5277971376578952843753025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98360338143 : Int) * (98360338143 : Int) * (5277971376578952843753025 : Int) = (9674756119605300688449 : Int) * 2297383593695 * 2297383593695 := rfl
  have hBridge6 : (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogY) = N3.frac (9674756119605300688449) (5277971376578952843753025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F03LogY ^ 2) = (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogY) := pow_two q11EdgeS000G039082F03LogY
  have hBridge8 : (q11EdgeS000G039082F03LogY ^ 2) = N3.frac (9674756119605300688449) (5277971376578952843753025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F03LogH2 = N3.frac (2267205471472504192900611278326969722261776566091935356463798930926244972768) (11321183169655227314787148922297263394849688204484842700575560409572815578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082F03LogH3 = N3.frac (306864328646234555671437685239452436839031566862007) (2144987602602977936734678372402817622565074142098125) := rfl
  have hInt19 : (5277971376578952843753025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2144987602602977936734678372402817622565074142098125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11321183169655227314787148922297263394849688204484842700575560409572815578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9674756119605300688449 : Int) * (306864328646234555671437685239452436839031566862007 : Int) * (11321183169655227314787148922297263394849688204484842700575560409572815578125 : Int) = (2968837541458729943181493867517043291838925194966816348686849011681857143 : Int) * 5277971376578952843753025 * 2144987602602977936734678372402817622565074142098125 := rfl
  have hBridge23 : ((q11EdgeS000G039082F03LogY ^ 2) * q11EdgeS000G039082F03LogH3) = N3.frac (2968837541458729943181493867517043291838925194966816348686849011681857143) (11321183169655227314787148922297263394849688204484842700575560409572815578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11321183169655227314787148922297263394849688204484842700575560409572815578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11321183169655227314787148922297263394849688204484842700575560409572815578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11321183169655227314787148922297263394849688204484842700575560409572815578125 + (2968837541458729943181493867517043291838925194966816348686849011681857143 : Int) * 5) * (11321183169655227314787148922297263394849688204484842700575560409572815578125 : Int) = (2267205471472504192900611278326969722261776566091935356463798930926244972768 : Int) * 5 * 11321183169655227314787148922297263394849688204484842700575560409572815578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G039082F03LogY ^ 2) * q11EdgeS000G039082F03LogH3)) = N3.frac (2267205471472504192900611278326969722261776566091935356463798930926244972768) (11321183169655227314787148922297263394849688204484842700575560409572815578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11321183169655227314787148922297263394849688204484842700575560409572815578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11321183169655227314787148922297263394849688204484842700575560409572815578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2267205471472504192900611278326969722261776566091935356463798930926244972768 : Int) * 11321183169655227314787148922297263394849688204484842700575560409572815578125 = (2267205471472504192900611278326969722261776566091935356463798930926244972768 : Int) * 11321183169655227314787148922297263394849688204484842700575560409572815578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G039082F03LogY ^ 2) * q11EdgeS000G039082F03LogH3)) = q11EdgeS000G039082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082F03LogY ^ 2) 2 3 q11EdgeS000G039082F03LogH3 q11EdgeS000G039082F03LogH2 q11EdgeS000G039082F03LogH3_exact hBridge32
theorem q11EdgeS000G039082F03LogH1_exact : hsum (q11EdgeS000G039082F03LogY ^ 2) 1 5 = q11EdgeS000G039082F03LogH1 := by
  have hBridge1 : q11EdgeS000G039082F03LogY = N3.frac (98360338143) (2297383593695) := rfl
  have hInt2 : (2297383593695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297383593695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5277971376578952843753025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98360338143 : Int) * (98360338143 : Int) * (5277971376578952843753025 : Int) = (9674756119605300688449 : Int) * 2297383593695 * 2297383593695 := rfl
  have hBridge6 : (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogY) = N3.frac (9674756119605300688449) (5277971376578952843753025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F03LogY ^ 2) = (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogY) := pow_two q11EdgeS000G039082F03LogY
  have hBridge8 : (q11EdgeS000G039082F03LogY ^ 2) = N3.frac (9674756119605300688449) (5277971376578952843753025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F03LogH1 = N3.frac (59818684698476266439680460659795820842819772022812043284607159604561350184921026409828679497064048621) (179258642155343018240822078053713323154885659149730369733171294176917122357335937365666180430277734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082F03LogH2 = N3.frac (2267205471472504192900611278326969722261776566091935356463798930926244972768) (11321183169655227314787148922297263394849688204484842700575560409572815578125) := rfl
  have hInt19 : (5277971376578952843753025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11321183169655227314787148922297263394849688204484842700575560409572815578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59752880718447672746940692684571107718295219716576789911057098058972374119111979121888726810092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9674756119605300688449 : Int) * (2267205471472504192900611278326969722261776566091935356463798930926244972768 : Int) * (59752880718447672746940692684571107718295219716576789911057098058972374119111979121888726810092578125 : Int) = (21934660009531230913255991741571041508184102078417791183353848529658688603015762646650895657156832 : Int) * 5277971376578952843753025 * 11321183169655227314787148922297263394849688204484842700575560409572815578125 := rfl
  have hBridge23 : ((q11EdgeS000G039082F03LogY ^ 2) * q11EdgeS000G039082F03LogH2) = N3.frac (21934660009531230913255991741571041508184102078417791183353848529658688603015762646650895657156832) (59752880718447672746940692684571107718295219716576789911057098058972374119111979121888726810092578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59752880718447672746940692684571107718295219716576789911057098058972374119111979121888726810092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (179258642155343018240822078053713323154885659149730369733171294176917122357335937365666180430277734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59752880718447672746940692684571107718295219716576789911057098058972374119111979121888726810092578125 + (21934660009531230913255991741571041508184102078417791183353848529658688603015762646650895657156832 : Int) * 3) * (179258642155343018240822078053713323154885659149730369733171294176917122357335937365666180430277734375 : Int) = (59818684698476266439680460659795820842819772022812043284607159604561350184921026409828679497064048621 : Int) * 3 * 59752880718447672746940692684571107718295219716576789911057098058972374119111979121888726810092578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G039082F03LogY ^ 2) * q11EdgeS000G039082F03LogH2)) = N3.frac (59818684698476266439680460659795820842819772022812043284607159604561350184921026409828679497064048621) (179258642155343018240822078053713323154885659149730369733171294176917122357335937365666180430277734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (179258642155343018240822078053713323154885659149730369733171294176917122357335937365666180430277734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (179258642155343018240822078053713323154885659149730369733171294176917122357335937365666180430277734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59818684698476266439680460659795820842819772022812043284607159604561350184921026409828679497064048621 : Int) * 179258642155343018240822078053713323154885659149730369733171294176917122357335937365666180430277734375 = (59818684698476266439680460659795820842819772022812043284607159604561350184921026409828679497064048621 : Int) * 179258642155343018240822078053713323154885659149730369733171294176917122357335937365666180430277734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G039082F03LogY ^ 2) * q11EdgeS000G039082F03LogH2)) = q11EdgeS000G039082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082F03LogY ^ 2) 1 4 q11EdgeS000G039082F03LogH2 q11EdgeS000G039082F03LogH1 q11EdgeS000G039082F03LogH2_exact hBridge32
theorem q11EdgeS000G039082F03LogH0_exact : hsum (q11EdgeS000G039082F03LogY ^ 2) 0 6 = q11EdgeS000G039082F03LogH0 := by
  have hBridge1 : q11EdgeS000G039082F03LogY = N3.frac (98360338143) (2297383593695) := rfl
  have hInt2 : (2297383593695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297383593695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5277971376578952843753025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98360338143 : Int) * (98360338143 : Int) * (5277971376578952843753025 : Int) = (9674756119605300688449 : Int) * 2297383593695 * 2297383593695 := rfl
  have hBridge6 : (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogY) = N3.frac (9674756119605300688449) (5277971376578952843753025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F03LogY ^ 2) = (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogY) := pow_two q11EdgeS000G039082F03LogY
  have hBridge8 : (q11EdgeS000G039082F03LogY ^ 2) = N3.frac (9674756119605300688449) (5277971376578952843753025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F03LogH0 = N3.frac (315566904495387673199796734654439670436814483405596488045908821809119658736103723227834768226254327000890977938706169187271068) (315373994100103232126548843245362895726161601339688548814315994030776811854781849264615488129770835248407427704838323017578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082F03LogH1 = N3.frac (59818684698476266439680460659795820842819772022812043284607159604561350184921026409828679497064048621) (179258642155343018240822078053713323154885659149730369733171294176917122357335937365666180430277734375) := rfl
  have hInt19 : (5277971376578952843753025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (179258642155343018240822078053713323154885659149730369733171294176917122357335937365666180430277734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (315373994100103232126548843245362895726161601339688548814315994030776811854781849264615488129770835248407427704838323017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9674756119605300688449 : Int) * (59818684698476266439680460659795820842819772022812043284607159604561350184921026409828679497064048621 : Int) * (315373994100103232126548843245362895726161601339688548814315994030776811854781849264615488129770835248407427704838323017578125 : Int) = (192910395284441073247891409076774710652882065907939231592827778342846881321873963219280096483491752483550233867846169692943 : Int) * 5277971376578952843753025 * 179258642155343018240822078053713323154885659149730369733171294176917122357335937365666180430277734375 := rfl
  have hBridge23 : ((q11EdgeS000G039082F03LogY ^ 2) * q11EdgeS000G039082F03LogH1) = N3.frac (192910395284441073247891409076774710652882065907939231592827778342846881321873963219280096483491752483550233867846169692943) (315373994100103232126548843245362895726161601339688548814315994030776811854781849264615488129770835248407427704838323017578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (315373994100103232126548843245362895726161601339688548814315994030776811854781849264615488129770835248407427704838323017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (315373994100103232126548843245362895726161601339688548814315994030776811854781849264615488129770835248407427704838323017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 315373994100103232126548843245362895726161601339688548814315994030776811854781849264615488129770835248407427704838323017578125 + (192910395284441073247891409076774710652882065907939231592827778342846881321873963219280096483491752483550233867846169692943 : Int) * 1) * (315373994100103232126548843245362895726161601339688548814315994030776811854781849264615488129770835248407427704838323017578125 : Int) = (315566904495387673199796734654439670436814483405596488045908821809119658736103723227834768226254327000890977938706169187271068 : Int) * 1 * 315373994100103232126548843245362895726161601339688548814315994030776811854781849264615488129770835248407427704838323017578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G039082F03LogY ^ 2) * q11EdgeS000G039082F03LogH1)) = N3.frac (315566904495387673199796734654439670436814483405596488045908821809119658736103723227834768226254327000890977938706169187271068) (315373994100103232126548843245362895726161601339688548814315994030776811854781849264615488129770835248407427704838323017578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (315373994100103232126548843245362895726161601339688548814315994030776811854781849264615488129770835248407427704838323017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (315373994100103232126548843245362895726161601339688548814315994030776811854781849264615488129770835248407427704838323017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (315566904495387673199796734654439670436814483405596488045908821809119658736103723227834768226254327000890977938706169187271068 : Int) * 315373994100103232126548843245362895726161601339688548814315994030776811854781849264615488129770835248407427704838323017578125 = (315566904495387673199796734654439670436814483405596488045908821809119658736103723227834768226254327000890977938706169187271068 : Int) * 315373994100103232126548843245362895726161601339688548814315994030776811854781849264615488129770835248407427704838323017578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G039082F03LogY ^ 2) * q11EdgeS000G039082F03LogH1)) = q11EdgeS000G039082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082F03LogY ^ 2) 0 5 q11EdgeS000G039082F03LogH1 q11EdgeS000G039082F03LogH0 q11EdgeS000G039082F03LogH1_exact hBridge32
theorem q11EdgeS000G039082F03LogP0_exact : (q11EdgeS000G039082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G039082F03LogP0 := by
  have hBridge1 : q11EdgeS000G039082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G039082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G039082F03LogP1_exact : (q11EdgeS000G039082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G039082F03LogP1 := by
  have hBridge1 : q11EdgeS000G039082F03LogP1 = N3.frac (9674756119605300688449) (5277971376578952843753025) := rfl
  have hBridge2 : q11EdgeS000G039082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G039082F03LogY = N3.frac (98360338143) (2297383593695) := rfl
  have hInt4 : (2297383593695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297383593695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5277971376578952843753025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98360338143 : Int) * (98360338143 : Int) * (5277971376578952843753025 : Int) = (9674756119605300688449 : Int) * 2297383593695 * 2297383593695 := rfl
  have hBridge8 : (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogY) = N3.frac (9674756119605300688449) (5277971376578952843753025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F03LogY ^ 2) = (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogY) := pow_two q11EdgeS000G039082F03LogY
  have hBridge10 : (q11EdgeS000G039082F03LogY ^ 2) = N3.frac (9674756119605300688449) (5277971376578952843753025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5277971376578952843753025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5277971376578952843753025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9674756119605300688449 : Int) * (5277971376578952843753025 : Int) = (9674756119605300688449 : Int) * 1 * 5277971376578952843753025 := rfl
  have hBridge15 : (q11EdgeS000G039082F03LogP0 * (q11EdgeS000G039082F03LogY ^ 2)) = N3.frac (9674756119605300688449) (5277971376578952843753025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5277971376578952843753025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5277971376578952843753025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9674756119605300688449 : Int) * 5277971376578952843753025 = (9674756119605300688449 : Int) * 5277971376578952843753025 := rfl
  have hBridge19 : (q11EdgeS000G039082F03LogP0 * (q11EdgeS000G039082F03LogY ^ 2)) = q11EdgeS000G039082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F03LogY ^ 2) 0 q11EdgeS000G039082F03LogP0 q11EdgeS000G039082F03LogP1 q11EdgeS000G039082F03LogP0_exact hBridge19
theorem q11EdgeS000G039082F03LogP2_exact : (q11EdgeS000G039082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G039082F03LogP2 := by
  have hBridge1 : q11EdgeS000G039082F03LogP2 = N3.frac (93600905973840215240180139662298833362025601) (27856981851986726451099719122114514578767196650625) := rfl
  have hBridge2 : q11EdgeS000G039082F03LogP1 = N3.frac (9674756119605300688449) (5277971376578952843753025) := rfl
  have hBridge3 : q11EdgeS000G039082F03LogY = N3.frac (98360338143) (2297383593695) := rfl
  have hInt4 : (2297383593695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297383593695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5277971376578952843753025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98360338143 : Int) * (98360338143 : Int) * (5277971376578952843753025 : Int) = (9674756119605300688449 : Int) * 2297383593695 * 2297383593695 := rfl
  have hBridge8 : (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogY) = N3.frac (9674756119605300688449) (5277971376578952843753025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F03LogY ^ 2) = (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogY) := pow_two q11EdgeS000G039082F03LogY
  have hBridge10 : (q11EdgeS000G039082F03LogY ^ 2) = N3.frac (9674756119605300688449) (5277971376578952843753025) := hBridge9.trans hBridge8
  have hInt11 : (5277971376578952843753025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5277971376578952843753025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27856981851986726451099719122114514578767196650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9674756119605300688449 : Int) * (9674756119605300688449 : Int) * (27856981851986726451099719122114514578767196650625 : Int) = (93600905973840215240180139662298833362025601 : Int) * 5277971376578952843753025 * 5277971376578952843753025 := rfl
  have hBridge15 : (q11EdgeS000G039082F03LogP1 * (q11EdgeS000G039082F03LogY ^ 2)) = N3.frac (93600905973840215240180139662298833362025601) (27856981851986726451099719122114514578767196650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27856981851986726451099719122114514578767196650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27856981851986726451099719122114514578767196650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93600905973840215240180139662298833362025601 : Int) * 27856981851986726451099719122114514578767196650625 = (93600905973840215240180139662298833362025601 : Int) * 27856981851986726451099719122114514578767196650625 := rfl
  have hBridge19 : (q11EdgeS000G039082F03LogP1 * (q11EdgeS000G039082F03LogY ^ 2)) = q11EdgeS000G039082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F03LogY ^ 2) 1 q11EdgeS000G039082F03LogP1 q11EdgeS000G039082F03LogP2 q11EdgeS000G039082F03LogP1_exact hBridge19
theorem q11EdgeS000G039082F03LogP3_exact : (q11EdgeS000G039082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G039082F03LogP3 := by
  have hBridge1 : q11EdgeS000G039082F03LogP3 = N3.frac (905565937871010969148625459929303612100184979713406144538462982849) (147028352852665289802430505484380044088956989668634320786695589734711890625) := rfl
  have hBridge2 : q11EdgeS000G039082F03LogP2 = N3.frac (93600905973840215240180139662298833362025601) (27856981851986726451099719122114514578767196650625) := rfl
  have hBridge3 : q11EdgeS000G039082F03LogY = N3.frac (98360338143) (2297383593695) := rfl
  have hInt4 : (2297383593695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297383593695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5277971376578952843753025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98360338143 : Int) * (98360338143 : Int) * (5277971376578952843753025 : Int) = (9674756119605300688449 : Int) * 2297383593695 * 2297383593695 := rfl
  have hBridge8 : (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogY) = N3.frac (9674756119605300688449) (5277971376578952843753025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F03LogY ^ 2) = (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogY) := pow_two q11EdgeS000G039082F03LogY
  have hBridge10 : (q11EdgeS000G039082F03LogY ^ 2) = N3.frac (9674756119605300688449) (5277971376578952843753025) := hBridge9.trans hBridge8
  have hInt11 : (27856981851986726451099719122114514578767196650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5277971376578952843753025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (147028352852665289802430505484380044088956989668634320786695589734711890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93600905973840215240180139662298833362025601 : Int) * (9674756119605300688449 : Int) * (147028352852665289802430505484380044088956989668634320786695589734711890625 : Int) = (905565937871010969148625459929303612100184979713406144538462982849 : Int) * 27856981851986726451099719122114514578767196650625 * 5277971376578952843753025 := rfl
  have hBridge15 : (q11EdgeS000G039082F03LogP2 * (q11EdgeS000G039082F03LogY ^ 2)) = N3.frac (905565937871010969148625459929303612100184979713406144538462982849) (147028352852665289802430505484380044088956989668634320786695589734711890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (147028352852665289802430505484380044088956989668634320786695589734711890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (147028352852665289802430505484380044088956989668634320786695589734711890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (905565937871010969148625459929303612100184979713406144538462982849 : Int) * 147028352852665289802430505484380044088956989668634320786695589734711890625 = (905565937871010969148625459929303612100184979713406144538462982849 : Int) * 147028352852665289802430505484380044088956989668634320786695589734711890625 := rfl
  have hBridge19 : (q11EdgeS000G039082F03LogP2 * (q11EdgeS000G039082F03LogY ^ 2)) = q11EdgeS000G039082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F03LogY ^ 2) 2 q11EdgeS000G039082F03LogP2 q11EdgeS000G039082F03LogP3 q11EdgeS000G039082F03LogP2_exact hBridge19
theorem q11EdgeS000G039082F03LogP4_exact : (q11EdgeS000G039082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G039082F03LogP4 := by
  have hBridge1 : q11EdgeS000G039082F03LogP4 = N3.frac (8761129599123676892116071689875513118872323812787551378186467012177233247909801779411201) (776011437901917827882346658241183217120717139176321946896845429337303559988467261323230218312890625) := rfl
  have hBridge2 : q11EdgeS000G039082F03LogP3 = N3.frac (905565937871010969148625459929303612100184979713406144538462982849) (147028352852665289802430505484380044088956989668634320786695589734711890625) := rfl
  have hBridge3 : q11EdgeS000G039082F03LogY = N3.frac (98360338143) (2297383593695) := rfl
  have hInt4 : (2297383593695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297383593695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5277971376578952843753025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98360338143 : Int) * (98360338143 : Int) * (5277971376578952843753025 : Int) = (9674756119605300688449 : Int) * 2297383593695 * 2297383593695 := rfl
  have hBridge8 : (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogY) = N3.frac (9674756119605300688449) (5277971376578952843753025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F03LogY ^ 2) = (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogY) := pow_two q11EdgeS000G039082F03LogY
  have hBridge10 : (q11EdgeS000G039082F03LogY ^ 2) = N3.frac (9674756119605300688449) (5277971376578952843753025) := hBridge9.trans hBridge8
  have hInt11 : (147028352852665289802430505484380044088956989668634320786695589734711890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5277971376578952843753025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (776011437901917827882346658241183217120717139176321946896845429337303559988467261323230218312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (905565937871010969148625459929303612100184979713406144538462982849 : Int) * (9674756119605300688449 : Int) * (776011437901917827882346658241183217120717139176321946896845429337303559988467261323230218312890625 : Int) = (8761129599123676892116071689875513118872323812787551378186467012177233247909801779411201 : Int) * 147028352852665289802430505484380044088956989668634320786695589734711890625 * 5277971376578952843753025 := rfl
  have hBridge15 : (q11EdgeS000G039082F03LogP3 * (q11EdgeS000G039082F03LogY ^ 2)) = N3.frac (8761129599123676892116071689875513118872323812787551378186467012177233247909801779411201) (776011437901917827882346658241183217120717139176321946896845429337303559988467261323230218312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (776011437901917827882346658241183217120717139176321946896845429337303559988467261323230218312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (776011437901917827882346658241183217120717139176321946896845429337303559988467261323230218312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8761129599123676892116071689875513118872323812787551378186467012177233247909801779411201 : Int) * 776011437901917827882346658241183217120717139176321946896845429337303559988467261323230218312890625 = (8761129599123676892116071689875513118872323812787551378186467012177233247909801779411201 : Int) * 776011437901917827882346658241183217120717139176321946896845429337303559988467261323230218312890625 := rfl
  have hBridge19 : (q11EdgeS000G039082F03LogP3 * (q11EdgeS000G039082F03LogY ^ 2)) = q11EdgeS000G039082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F03LogY ^ 2) 3 q11EdgeS000G039082F03LogP3 q11EdgeS000G039082F03LogP4 q11EdgeS000G039082F03LogP3_exact hBridge19
theorem q11EdgeS000G039082F03LogP5_exact : (q11EdgeS000G039082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G039082F03LogP5 := by
  have hBridge1 : q11EdgeS000G039082F03LogP5 = N3.frac (84761792203776927827719340449759881789373876101476321921549166288046562121271506076799460399221644199161917249) (4095766157144197819825309652537180463976124692723227906679428493906192361750413626813188157529491366862434126036861337890625) := rfl
  have hBridge2 : q11EdgeS000G039082F03LogP4 = N3.frac (8761129599123676892116071689875513118872323812787551378186467012177233247909801779411201) (776011437901917827882346658241183217120717139176321946896845429337303559988467261323230218312890625) := rfl
  have hBridge3 : q11EdgeS000G039082F03LogY = N3.frac (98360338143) (2297383593695) := rfl
  have hInt4 : (2297383593695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297383593695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5277971376578952843753025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98360338143 : Int) * (98360338143 : Int) * (5277971376578952843753025 : Int) = (9674756119605300688449 : Int) * 2297383593695 * 2297383593695 := rfl
  have hBridge8 : (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogY) = N3.frac (9674756119605300688449) (5277971376578952843753025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F03LogY ^ 2) = (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogY) := pow_two q11EdgeS000G039082F03LogY
  have hBridge10 : (q11EdgeS000G039082F03LogY ^ 2) = N3.frac (9674756119605300688449) (5277971376578952843753025) := hBridge9.trans hBridge8
  have hInt11 : (776011437901917827882346658241183217120717139176321946896845429337303559988467261323230218312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5277971376578952843753025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4095766157144197819825309652537180463976124692723227906679428493906192361750413626813188157529491366862434126036861337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8761129599123676892116071689875513118872323812787551378186467012177233247909801779411201 : Int) * (9674756119605300688449 : Int) * (4095766157144197819825309652537180463976124692723227906679428493906192361750413626813188157529491366862434126036861337890625 : Int) = (84761792203776927827719340449759881789373876101476321921549166288046562121271506076799460399221644199161917249 : Int) * 776011437901917827882346658241183217120717139176321946896845429337303559988467261323230218312890625 * 5277971376578952843753025 := rfl
  have hBridge15 : (q11EdgeS000G039082F03LogP4 * (q11EdgeS000G039082F03LogY ^ 2)) = N3.frac (84761792203776927827719340449759881789373876101476321921549166288046562121271506076799460399221644199161917249) (4095766157144197819825309652537180463976124692723227906679428493906192361750413626813188157529491366862434126036861337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4095766157144197819825309652537180463976124692723227906679428493906192361750413626813188157529491366862434126036861337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4095766157144197819825309652537180463976124692723227906679428493906192361750413626813188157529491366862434126036861337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84761792203776927827719340449759881789373876101476321921549166288046562121271506076799460399221644199161917249 : Int) * 4095766157144197819825309652537180463976124692723227906679428493906192361750413626813188157529491366862434126036861337890625 = (84761792203776927827719340449759881789373876101476321921549166288046562121271506076799460399221644199161917249 : Int) * 4095766157144197819825309652537180463976124692723227906679428493906192361750413626813188157529491366862434126036861337890625 := rfl
  have hBridge19 : (q11EdgeS000G039082F03LogP4 * (q11EdgeS000G039082F03LogY ^ 2)) = q11EdgeS000G039082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F03LogY ^ 2) 4 q11EdgeS000G039082F03LogP4 q11EdgeS000G039082F03LogP5 q11EdgeS000G039082F03LogP4_exact hBridge19
theorem q11EdgeS000G039082F03LogP6_exact : (q11EdgeS000G039082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G039082F03LogP6 := by
  have hBridge1 : q11EdgeS000G039082F03LogP6 = N3.frac (820049667832203698587366322143099331262253446735354775661000880349013054362441689368234551888801585499243187194028832410642468156801) (21617336542567849461545622065653518614578081869524839175638658304322576225057995263244350123619375845165674142420737925968628620877468475761962890625) := rfl
  have hBridge2 : q11EdgeS000G039082F03LogP5 = N3.frac (84761792203776927827719340449759881789373876101476321921549166288046562121271506076799460399221644199161917249) (4095766157144197819825309652537180463976124692723227906679428493906192361750413626813188157529491366862434126036861337890625) := rfl
  have hBridge3 : q11EdgeS000G039082F03LogY = N3.frac (98360338143) (2297383593695) := rfl
  have hInt4 : (2297383593695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297383593695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5277971376578952843753025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98360338143 : Int) * (98360338143 : Int) * (5277971376578952843753025 : Int) = (9674756119605300688449 : Int) * 2297383593695 * 2297383593695 := rfl
  have hBridge8 : (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogY) = N3.frac (9674756119605300688449) (5277971376578952843753025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F03LogY ^ 2) = (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogY) := pow_two q11EdgeS000G039082F03LogY
  have hBridge10 : (q11EdgeS000G039082F03LogY ^ 2) = N3.frac (9674756119605300688449) (5277971376578952843753025) := hBridge9.trans hBridge8
  have hInt11 : (4095766157144197819825309652537180463976124692723227906679428493906192361750413626813188157529491366862434126036861337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5277971376578952843753025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21617336542567849461545622065653518614578081869524839175638658304322576225057995263244350123619375845165674142420737925968628620877468475761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (84761792203776927827719340449759881789373876101476321921549166288046562121271506076799460399221644199161917249 : Int) * (9674756119605300688449 : Int) * (21617336542567849461545622065653518614578081869524839175638658304322576225057995263244350123619375845165674142420737925968628620877468475761962890625 : Int) = (820049667832203698587366322143099331262253446735354775661000880349013054362441689368234551888801585499243187194028832410642468156801 : Int) * 4095766157144197819825309652537180463976124692723227906679428493906192361750413626813188157529491366862434126036861337890625 * 5277971376578952843753025 := rfl
  have hBridge15 : (q11EdgeS000G039082F03LogP5 * (q11EdgeS000G039082F03LogY ^ 2)) = N3.frac (820049667832203698587366322143099331262253446735354775661000880349013054362441689368234551888801585499243187194028832410642468156801) (21617336542567849461545622065653518614578081869524839175638658304322576225057995263244350123619375845165674142420737925968628620877468475761962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21617336542567849461545622065653518614578081869524839175638658304322576225057995263244350123619375845165674142420737925968628620877468475761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21617336542567849461545622065653518614578081869524839175638658304322576225057995263244350123619375845165674142420737925968628620877468475761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (820049667832203698587366322143099331262253446735354775661000880349013054362441689368234551888801585499243187194028832410642468156801 : Int) * 21617336542567849461545622065653518614578081869524839175638658304322576225057995263244350123619375845165674142420737925968628620877468475761962890625 = (820049667832203698587366322143099331262253446735354775661000880349013054362441689368234551888801585499243187194028832410642468156801 : Int) * 21617336542567849461545622065653518614578081869524839175638658304322576225057995263244350123619375845165674142420737925968628620877468475761962890625 := rfl
  have hBridge19 : (q11EdgeS000G039082F03LogP5 * (q11EdgeS000G039082F03LogY ^ 2)) = q11EdgeS000G039082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F03LogY ^ 2) 5 q11EdgeS000G039082F03LogP5 q11EdgeS000G039082F03LogP6 q11EdgeS000G039082F03LogP5_exact hBridge19
def q11EdgeS000G039082F03LogPositive : QI := ⟨((3904823645701 : Rat) / 1099511627776), ((3904823645703 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G039082F03LogPositive_exact : logPos q11EdgeS000G039082F03LogArgument q11EdgeS000G039082F03LogK = q11EdgeS000G039082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G039082F03LogArgument q11EdgeS000G039082F03LogK q11EdgeS000G039082F03LogDown q11EdgeS000G039082F03LogUp q11EdgeS000G039082F03LogY q11EdgeS000G039082F03LogH0 q11EdgeS000G039082F03LogP6 q11EdgeS000G039082F03LogPositive
    q11EdgeS000G039082F03LogDown_exact q11EdgeS000G039082F03LogUp_exact q11EdgeS000G039082F03LogY_exact q11EdgeS000G039082F03LogH0_exact q11EdgeS000G039082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082F03LogDown = N3.frac (1197871965919) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G039082F03LogUp = N3.frac (37433498935) (34359738368) := rfl
  have hBridge6 : q11EdgeS000G039082F03LogY = N3.frac (98360338143) (2297383593695) := rfl
  have hBridge7 : q11EdgeS000G039082F03LogH0 = N3.frac (315566904495387673199796734654439670436814483405596488045908821809119658736103723227834768226254327000890977938706169187271068) (315373994100103232126548843245362895726161601339688548814315994030776811854781849264615488129770835248407427704838323017578125) := rfl
  have hBridge8 : q11EdgeS000G039082F03LogP6 = N3.frac (820049667832203698587366322143099331262253446735354775661000880349013054362441689368234551888801585499243187194028832410642468156801) (21617336542567849461545622065653518614578081869524839175638658304322576225057995263244350123619375845165674142420737925968628620877468475761962890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1197871965919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197871965918 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G039082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2297383593695 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2297383593694 rfl
  have hInt15 : (0 : Int) * 2297383593695 ≤ (98360338143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98360338143 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G039082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2297383593695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (315373994100103232126548843245362895726161601339688548814315994030776811854781849264615488129770835248407427704838323017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (724535039923640890993375558512977036027780696314089604707072709629742200451413603333800123121929535999788034286072372273080869467919921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98360338143 : Int) * (315566904495387673199796734654439670436814483405596488045908821809119658736103723227834768226254327000890977938706169187271068 : Int) * (724535039923640890993375558512977036027780696314089604707072709629742200451413603333800123121929535999788034286072372273080869467919921875 : Int) = (31039267432906118319805985619477932240358553103534332782808849020891742634431926219011111232466407934124531652329091929180149739880746724 : Int) * 2297383593695 * 315373994100103232126548843245362895726161601339688548814315994030776811854781849264615488129770835248407427704838323017578125 := rfl
  have hBridge21 : (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogH0) = N3.frac (31039267432906118319805985619477932240358553103534332782808849020891742634431926219011111232466407934124531652329091929180149739880746724) (724535039923640890993375558512977036027780696314089604707072709629742200451413603333800123121929535999788034286072372273080869467919921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (724535039923640890993375558512977036027780696314089604707072709629742200451413603333800123121929535999788034286072372273080869467919921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (724535039923640890993375558512977036027780696314089604707072709629742200451413603333800123121929535999788034286072372273080869467919921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (31039267432906118319805985619477932240358553103534332782808849020891742634431926219011111232466407934124531652329091929180149739880746724 : Int) * (724535039923640890993375558512977036027780696314089604707072709629742200451413603333800123121929535999788034286072372273080869467919921875 : Int) = (62078534865812236639611971238955864480717106207068665565617698041783485268863852438022222464932815868249063304658183858360299479761493448 : Int) * 1 * 724535039923640890993375558512977036027780696314089604707072709629742200451413603333800123121929535999788034286072372273080869467919921875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogH0)) = N3.frac (62078534865812236639611971238955864480717106207068665565617698041783485268863852438022222464932815868249063304658183858360299479761493448) (724535039923640890993375558512977036027780696314089604707072709629742200451413603333800123121929535999788034286072372273080869467919921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2297383593695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21617336542567849461545622065653518614578081869524839175638658304322576225057995263244350123619375845165674142420737925968628620877468475761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49663314312278772339333451930385369823480971341588899127395662111952755120444304267664592631905499179499594353971892143055588884862310231100092309051292724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98360338143 : Int) * (820049667832203698587366322143099331262253446735354775661000880349013054362441689368234551888801585499243187194028832410642468156801 : Int) * (49663314312278772339333451930385369823480971341588899127395662111952755120444304267664592631905499179499594353971892143055588884862310231100092309051292724609375 : Int) = (80660362622030385577908602873805518656992420033056735167085952928949607883411005845379718566718603284740085362993723306402270999779056305160543 : Int) * 2297383593695 * 21617336542567849461545622065653518614578081869524839175638658304322576225057995263244350123619375845165674142420737925968628620877468475761962890625 := rfl
  have hBridge31 : (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogP6) = N3.frac (80660362622030385577908602873805518656992420033056735167085952928949607883411005845379718566718603284740085362993723306402270999779056305160543) (49663314312278772339333451930385369823480971341588899127395662111952755120444304267664592631905499179499594353971892143055588884862310231100092309051292724609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2297383593695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2297383593695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5277971376578952843753025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (98360338143 : Int) * (98360338143 : Int) * (5277971376578952843753025 : Int) = (9674756119605300688449 : Int) * 2297383593695 * 2297383593695 := rfl
  have hBridge36 : (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogY) = N3.frac (9674756119605300688449) (5277971376578952843753025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G039082F03LogY ^ 2) = (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogY) := pow_two q11EdgeS000G039082F03LogY
  have hBridge38 : (q11EdgeS000G039082F03LogY ^ 2) = N3.frac (9674756119605300688449) (5277971376578952843753025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5277971376578952843753025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5277971376578952843753025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5277971376578952843753025 - (9674756119605300688449 : Int) * 1) * (5277971376578952843753025 : Int) = (5268296620459347543064576 : Int) * 1 * 5277971376578952843753025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G039082F03LogY ^ 2)) = N3.frac (5268296620459347543064576) (5277971376578952843753025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49663314312278772339333451930385369823480971341588899127395662111952755120444304267664592631905499179499594353971892143055588884862310231100092309051292724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5277971376578952843753025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49572279249793451358016984713438650276607171736027042474397966606309428835245236460562343926017576657712869094507968775434845156238729282948386573516800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5268296620459347543064576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (80660362622030385577908602873805518656992420033056735167085952928949607883411005845379718566718603284740085362993723306402270999779056305160543 : Int) * 5277971376578952843753025 * (49572279249793451358016984713438650276607171736027042474397966606309428835245236460562343926017576657712869094507968775434845156238729282948386573516800000000000 : Int) = (80660362622030385577908602873805518656992420033056735167085952928949607883411005845379718566718603284740085362993723306402270999779056305160543 : Int) * 49663314312278772339333451930385369823480971341588899127395662111952755120444304267664592631905499179499594353971892143055588884862310231100092309051292724609375 * (5268296620459347543064576 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogP6) / ((1 : Rat) - (q11EdgeS000G039082F03LogY ^ 2))) = N3.frac (80660362622030385577908602873805518656992420033056735167085952928949607883411005845379718566718603284740085362993723306402270999779056305160543) (49572279249793451358016984713438650276607171736027042474397966606309428835245236460562343926017576657712869094507968775434845156238729282948386573516800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49572279249793451358016984713438650276607171736027042474397966606309428835245236460562343926017576657712869094507968775434845156238729282948386573516800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24786139624896725679008492356719325138303585868013521237198983303154714417622618230281171963008788328856434547253984387717422578119364641474193286758400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (80660362622030385577908602873805518656992420033056735167085952928949607883411005845379718566718603284740085362993723306402270999779056305160543 : Int) * (24786139624896725679008492356719325138303585868013521237198983303154714417622618230281171963008788328856434547253984387717422578119364641474193286758400000000000 : Int) = (80660362622030385577908602873805518656992420033056735167085952928949607883411005845379718566718603284740085362993723306402270999779056305160543 : Int) * 1 * 49572279249793451358016984713438650276607171736027042474397966606309428835245236460562343926017576657712869094507968775434845156238729282948386573516800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogP6) / ((1 : Rat) - (q11EdgeS000G039082F03LogY ^ 2)))) = N3.frac (80660362622030385577908602873805518656992420033056735167085952928949607883411005845379718566718603284740085362993723306402270999779056305160543) (24786139624896725679008492356719325138303585868013521237198983303154714417622618230281171963008788328856434547253984387717422578119364641474193286758400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G039082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G039082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G039082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G039082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((37433498935 : Int) * 1099511627776 - (1197871965919 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G039082F03LogUp - q11EdgeS000G039082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1197871965919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1197871965919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1197871965919 : Int) = (1 : Int) * 1099511627776 * (1197871965919 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G039082F03LogUp - q11EdgeS000G039082F03LogDown) / q11EdgeS000G039082F03LogDown) = N3.frac (1) (1197871965919) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (724535039923640890993375558512977036027780696314089604707072709629742200451413603333800123121929535999788034286072372273080869467919921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24786139624896725679008492356719325138303585868013521237198983303154714417622618230281171963008788328856434547253984387717422578119364641474193286758400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1908532751117047877283653911467388035649376111837041135264321714342913010156941603731650241151676701321945460138556797854241538515191077393512883080396800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((62078534865812236639611971238955864480717106207068665565617698041783485268863852438022222464932815868249063304658183858360299479761493448 : Int) * 24786139624896725679008492356719325138303585868013521237198983303154714417622618230281171963008788328856434547253984387717422578119364641474193286758400000000000 - (80660362622030385577908602873805518656992420033056735167085952928949607883411005845379718566718603284740085362993723306402270999779056305160543 : Int) * 724535039923640890993375558512977036027780696314089604707072709629742200451413603333800123121929535999788034286072372273080869467919921875) * (1908532751117047877283653911467388035649376111837041135264321714342913010156941603731650241151676701321945460138556797854241538515191077393512883080396800000000000 : Int) = (163524067718313184944535765732142020315127884065108092624707625162627099751456478873073567707620470990503130959239477442459613656261757803955453367289902735087213 : Int) * 724535039923640890993375558512977036027780696314089604707072709629742200451413603333800123121929535999788034286072372273080869467919921875 * 24786139624896725679008492356719325138303585868013521237198983303154714417622618230281171963008788328856434547253984387717422578119364641474193286758400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogP6) / ((1 : Rat) - (q11EdgeS000G039082F03LogY ^ 2))))) = N3.frac (163524067718313184944535765732142020315127884065108092624707625162627099751456478873073567707620470990503130959239477442459613656261757803955453367289902735087213) (1908532751117047877283653911467388035649376111837041135264321714342913010156941603731650241151676701321945460138556797854241538515191077393512883080396800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G039082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1908532751117047877283653911467388035649376111837041135264321714342913010156941603731650241151676701321945460138556797854241538515191077393512883080396800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3727603029525484135319636545834742257127687718431720967313128348326001972962776569788379377249368557269424726833118745809065504912482573034204849766400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((163524067718313184944535765732142020315127884065108092624707625162627099751456478873073567707620470990503130959239477442459613656261757803955453367289902735087213 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1908532751117047877283653911467388035649376111837041135264321714342913010156941603731650241151676701321945460138556797854241538515191077393512883080396800000000000) * (3727603029525484135319636545834742257127687718431720967313128348326001972962776569788379377249368557269424726833118745809065504912482573034204849766400000000000000000000 : Int) = (13238270595573829930759487773488444510469521636901611664482471393646666976018174200579385595449686016687574911628492117194063691975004237959073109963797860674511453741569 : Int) * 1908532751117047877283653911467388035649376111837041135264321714342913010156941603731650241151676701321945460138556797854241538515191077393512883080396800000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogP6) / ((1 : Rat) - (q11EdgeS000G039082F03LogY ^ 2))))) + ((q11EdgeS000G039082F03LogK : Rat) * L2.lo)) = N3.frac (13238270595573829930759487773488444510469521636901611664482471393646666976018174200579385595449686016687574911628492117194063691975004237959073109963797860674511453741569) (3727603029525484135319636545834742257127687718431720967313128348326001972962776569788379377249368557269424726833118745809065504912482573034204849766400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (724535039923640890993375558512977036027780696314089604707072709629742200451413603333800123121929535999788034286072372273080869467919921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24786139624896725679008492356719325138303585868013521237198983303154714417622618230281171963008788328856434547253984387717422578119364641474193286758400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (381706550223409575456730782293477607129875222367408227052864342868582602031388320746330048230335340264389092027711359570848307703038215478702576616079360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((62078534865812236639611971238955864480717106207068665565617698041783485268863852438022222464932815868249063304658183858360299479761493448 : Int) * 24786139624896725679008492356719325138303585868013521237198983303154714417622618230281171963008788328856434547253984387717422578119364641474193286758400000000000 + (80660362622030385577908602873805518656992420033056735167085952928949607883411005845379718566718603284740085362993723306402270999779056305160543 : Int) * 724535039923640890993375558512977036027780696314089604707072709629742200451413603333800123121929535999788034286072372273080869467919921875) * (381706550223409575456730782293477607129875222367408227052864342868582602031388320746330048230335340264389092027711359570848307703038215478702576616079360000000000 : Int) = (32704813543662639473246321904964279862610545326231593160308062050672863096538645986262636350583074235795958046780876658486551911459029397981037466652914745962167 : Int) * 724535039923640890993375558512977036027780696314089604707072709629742200451413603333800123121929535999788034286072372273080869467919921875 * 24786139624896725679008492356719325138303585868013521237198983303154714417622618230281171963008788328856434547253984387717422578119364641474193286758400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogP6) / ((1 : Rat) - (q11EdgeS000G039082F03LogY ^ 2))))) = N3.frac (32704813543662639473246321904964279862610545326231593160308062050672863096538645986262636350583074235795958046780876658486551911459029397981037466652914745962167) (381706550223409575456730782293477607129875222367408227052864342868582602031388320746330048230335340264389092027711359570848307703038215478702576616079360000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (381706550223409575456730782293477607129875222367408227052864342868582602031388320746330048230335340264389092027711359570848307703038215478702576616079360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1197871965919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (381706550223409575456730782293477607129875222367408227052864342868582602031388320746330048230335340264389092027711359570848307703038215478702576616079360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((32704813543662639473246321904964279862610545326231593160308062050672863096538645986262636350583074235795958046780876658486551911459029397981037466652914745962167 : Int) * 1197871965919 + (1 : Int) * 381706550223409575456730782293477607129875222367408227052864342868582602031388320746330048230335340264389092027711359570848307703038215478702576616079360000000000) * (381706550223409575456730782293477607129875222367408227052864342868582602031388320746330048230335340264389092027711359570848307703038215478702576616079360000000000 : Int) = (32704813543981293353697198522084520397799943932192638340532484204526860659188639921095265891783784697257406830400516391754090604292516196371100671578354745962167 : Int) * 381706550223409575456730782293477607129875222367408227052864342868582602031388320746330048230335340264389092027711359570848307703038215478702576616079360000000000 * 1197871965919 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogP6) / ((1 : Rat) - (q11EdgeS000G039082F03LogY ^ 2))))) + ((q11EdgeS000G039082F03LogUp - q11EdgeS000G039082F03LogDown) / q11EdgeS000G039082F03LogDown)) = N3.frac (32704813543981293353697198522084520397799943932192638340532484204526860659188639921095265891783784697257406830400516391754090604292516196371100671578354745962167) (381706550223409575456730782293477607129875222367408227052864342868582602031388320746330048230335340264389092027711359570848307703038215478702576616079360000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G039082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (381706550223409575456730782293477607129875222367408227052864342868582602031388320746330048230335340264389092027711359570848307703038215478702576616079360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3727603029525484135319636545834742257127687718431720967313128348326001972962776569788379377249368557269424726833118745809065504912482573034204849766400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((32704813543981293353697198522084520397799943932192638340532484204526860659188639921095265891783784697257406830400516391754090604292516196371100671578354745962167 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 381706550223409575456730782293477607129875222367408227052864342868582602031388320746330048230335340264389092027711359570848307703038215478702576616079360000000000) * (3727603029525484135319636545834742257127687718431720967313128348326001972962776569788379377249368557269424726833118745809065504912482573034204849766400000000000000000000 : Int) = (13238270595576941809340528575507713692227900748528939866154740292902902150277565468751489749360004689567344744438104398488830423744327689457454472626254552826252052209151 : Int) * 381706550223409575456730782293477607129875222367408227052864342868582602031388320746330048230335340264389092027711359570848307703038215478702576616079360000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogP6) / ((1 : Rat) - (q11EdgeS000G039082F03LogY ^ 2))))) + ((q11EdgeS000G039082F03LogUp - q11EdgeS000G039082F03LogDown) / q11EdgeS000G039082F03LogDown)) + ((q11EdgeS000G039082F03LogK : Rat) * L2.hi)) = N3.frac (13238270595576941809340528575507713692227900748528939866154740292902902150277565468751489749360004689567344744438104398488830423744327689457454472626254552826252052209151) (3727603029525484135319636545834742257127687718431720967313128348326001972962776569788379377249368557269424726833118745809065504912482573034204849766400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3727603029525484135319636545834742257127687718431720967313128348326001972962776569788379377249368557269424726833118745809065504912482573034204849766400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3904823645701 : Int) * 3727603029525484135319636545834742257127687718431720967313128348326001972962776569788379377249368557269424726833118745809065504912482573034204849766400000000000000000000 ≤ (13238270595573829930759487773488444510469521636901611664482471393646666976018174200579385595449686016687574911628492117194063691975004237959073109963797860674511453741569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 745422590092977943556554889576099670947628545738795098130426880498232630004964427487943719267323187087937518429647899376652204826148365996984007012145816948656826220544 rfl
  have hInt114 : (13238270595573829930759487773488444510469521636901611664482471393646666976018174200579385595449686016687574911628492117194063691975004237959073109963797860674511453741569 : Int) * 1099511627776 < ((3904823645701 : Int)+1) * 3727603029525484135319636545834742257127687718431720967313128348326001972962776569788379377249368557269424726833118745809065504912482573034204849766400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2982180439432506191763081656258642586180059172692925869182701467827769342957812142300435657982045370181487208403470846432413300086334207037220842754254183051343173779455 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogP6) / ((1 : Rat) - (q11EdgeS000G039082F03LogY ^ 2))))) + ((q11EdgeS000G039082F03LogK : Rat) * L2.lo))) = N3.frac (3904823645701) 1099511627776 := root129_rdn_cert (3904823645701 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3727603029525484135319636545834742257127687718431720967313128348326001972962776569788379377249368557269424726833118745809065504912482573034204849766400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3904823645703 : Int)-1) * 3727603029525484135319636545834742257127687718431720967313128348326001972962776569788379377249368557269424726833118745809065504912482573034204849766400000000000000000000 < (13238270595576941809340528575507713692227900748528939866154740292902902150277565468751489749360004689567344744438104398488830423744327689457454472626254552826252052209151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 439366244648935168716124096808380366500380133774256831220190699582539179833366238645283882941749042534683697446295271467987399149544083181525988110575229744152812978175 rfl
  have hInt118 : (13238270595576941809340528575507713692227900748528939866154740292902902150277565468751489749360004689567344744438104398488830423744327689457454472626254552826252052209151 : Int) * 1099511627776 ≤ (3904823645703 : Int) * 3727603029525484135319636545834742257127687718431720967313128348326001972962776569788379377249368557269424726833118745809065504912482573034204849766400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3288236784876548966603512449026361890627307584657464136092937648743462793129410331143095494307619514734741029386823474341078105762938489852678861655824770255847187021824 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogP6) / ((1 : Rat) - (q11EdgeS000G039082F03LogY ^ 2))))) + ((q11EdgeS000G039082F03LogUp - q11EdgeS000G039082F03LogDown) / q11EdgeS000G039082F03LogDown)) + ((q11EdgeS000G039082F03LogK : Rat) * L2.hi))) = N3.frac (3904823645703) 1099511627776 := root129_rup_cert (3904823645703 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G039082F03LogPositive.lo = N3.frac (3904823645701) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G039082F03LogPositive.hi = N3.frac (3904823645703) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3904823645701 : Int) * 1099511627776 = (3904823645701 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogP6) / ((1 : Rat) - (q11EdgeS000G039082F03LogY ^ 2))))) + ((q11EdgeS000G039082F03LogK : Rat) * L2.lo))) = q11EdgeS000G039082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3904823645703 : Int) * 1099511627776 = (3904823645703 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G039082F03LogY * q11EdgeS000G039082F03LogP6) / ((1 : Rat) - (q11EdgeS000G039082F03LogY ^ 2))))) + ((q11EdgeS000G039082F03LogUp - q11EdgeS000G039082F03LogDown) / q11EdgeS000G039082F03LogDown)) + ((q11EdgeS000G039082F03LogK : Rat) * L2.hi))) = q11EdgeS000G039082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G039082F03LogValue : QI := ⟨((3904823645701 : Rat) / 1099511627776), ((3904823645703 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G039082F03LogValue_exact : logI q11EdgeS000G039082F03LogArgument = q11EdgeS000G039082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G039082F03LogArgument q11EdgeS000G039082F03LogK q11EdgeS000G039082F03LogPositive q11EdgeS000G039082F03LogValue q11EdgeS000G039082F03LogK_exact q11EdgeS000G039082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082F03LogArgument = N3.frac (873168223112115770476511918805210424216962601) (25045941929481746637651382504050840025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25045941929481746637651382504050840025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25045941929481746637651382504050840024999999 rfl
  have hInt7 : (0 : Int) * 25045941929481746637651382504050840025000000 < (873168223112115770476511918805210424216962601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 873168223112115770476511918805210424216962600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G039082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G039082F03LogPositive.lo = N3.frac (3904823645701) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G039082F03LogPositive.hi = N3.frac (3904823645703) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G039082F03LogValue.lo = N3.frac (3904823645701) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G039082F03LogValue.hi = N3.frac (3904823645703) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3904823645701 : Int) * 1099511627776 = (3904823645701 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G039082F03LogPositive.lo = q11EdgeS000G039082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3904823645703 : Int) * 1099511627776 = (3904823645703 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G039082F03LogPositive.hi = q11EdgeS000G039082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G039082F03AtanMagnitude : Rat := ((29547382563734969636301 : Rat) / 346996749850000000000)
def q11EdgeS000G039082F03AtanReduced : Rat := ((346996749850000000000 : Rat) / 29547382563734969636301)
def q11EdgeS000G039082F03AtanRatio : Rat := ((346996749850000000000 : Rat) / 29547382563734969636301)
def q11EdgeS000G039082F03AtanDown : Rat := ((12912377617 : Rat) / 1099511627776)
def q11EdgeS000G039082F03AtanUp : Rat := ((6456188809 : Rat) / 549755813888)
def q11EdgeS000G039082F03AtanIndex : Nat := 0
theorem q11EdgeS000G039082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G039082F03AtanArgument = q11EdgeS000G039082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G039082F03AtanArgument = N3.frac (29547382563734969636301) (346996749850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt5 : (0 : Int) * 346996749850000000000 ≤ (29547382563734969636301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29547382563734969636301 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G039082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G039082F03AtanMagnitude = N3.frac (29547382563734969636301) (346996749850000000000) := rfl
  have hInt8 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29547382563734969636301 : Int) * 346996749850000000000 = (29547382563734969636301 : Int) * 346996749850000000000 := rfl
  have hBridge11 : q11EdgeS000G039082F03AtanArgument = q11EdgeS000G039082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G039082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G039082F03AtanMagnitude = q11EdgeS000G039082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G039082F03AtanMagnitude = N3.frac (29547382563734969636301) (346996749850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt5 : (1 : Int) * 346996749850000000000 < (29547382563734969636301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29200385813884969636300 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G039082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29547382563734969636301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29547382563734969636301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 346996749850000000000 * (29547382563734969636301 : Int) = (346996749850000000000 : Int) * 1 * (29547382563734969636301 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G039082F03AtanMagnitude) = N3.frac (346996749850000000000) (29547382563734969636301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G039082F03AtanReduced = N3.frac (346996749850000000000) (29547382563734969636301) := rfl
  have hInt14 : (29547382563734969636301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29547382563734969636301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (346996749850000000000 : Int) * 29547382563734969636301 = (346996749850000000000 : Int) * 29547382563734969636301 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G039082F03AtanMagnitude) = q11EdgeS000G039082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G039082F03AtanIndex_exact : atIdx q11EdgeS000G039082F03AtanReduced = q11EdgeS000G039082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G039082F03AtanReduced = N3.frac (346996749850000000000) (29547382563734969636301) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29547382563734969636301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29547382563734969636300 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (346996749850000000000 : Int) * 8 < (1 : Int) * 29547382563734969636301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26771408564934969636300 rfl
  have hBridge13 : q11EdgeS000G039082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G039082F03AtanIndex]
theorem q11EdgeS000G039082F03AtanRatio_exact : (q11EdgeS000G039082F03AtanReduced - (q11EdgeS000G039082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G039082F03AtanReduced * ((q11EdgeS000G039082F03AtanIndex : Rat) / 4)) = q11EdgeS000G039082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G039082F03AtanReduced = N3.frac (346996749850000000000) (29547382563734969636301) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G039082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G039082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G039082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G039082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29547382563734969636301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29547382563734969636301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((346996749850000000000 : Int) * 1 - (0 : Int) * 29547382563734969636301) * (29547382563734969636301 : Int) = (346996749850000000000 : Int) * 29547382563734969636301 * 1 := rfl
  have hBridge16 : (q11EdgeS000G039082F03AtanReduced - ((q11EdgeS000G039082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (346996749850000000000) (29547382563734969636301) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29547382563734969636301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (346996749850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29547382563734969636301 * 1 := rfl
  have hBridge22 : (q11EdgeS000G039082F03AtanReduced * ((q11EdgeS000G039082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G039082F03AtanReduced * ((q11EdgeS000G039082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29547382563734969636301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29547382563734969636301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (346996749850000000000 : Int) * 1 * (29547382563734969636301 : Int) = (346996749850000000000 : Int) * 29547382563734969636301 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G039082F03AtanReduced - ((q11EdgeS000G039082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G039082F03AtanReduced * ((q11EdgeS000G039082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (346996749850000000000) (29547382563734969636301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G039082F03AtanRatio = N3.frac (346996749850000000000) (29547382563734969636301) := rfl
  have hInt35 : (29547382563734969636301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29547382563734969636301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (346996749850000000000 : Int) * 29547382563734969636301 = (346996749850000000000 : Int) * 29547382563734969636301 := rfl
  have hBridge38 : ((q11EdgeS000G039082F03AtanReduced - ((q11EdgeS000G039082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G039082F03AtanReduced * ((q11EdgeS000G039082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G039082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G039082F03AtanDown_exact : rdn q11EdgeS000G039082F03AtanRatio = q11EdgeS000G039082F03AtanDown := by
  have hBridge1 : q11EdgeS000G039082F03AtanRatio = N3.frac (346996749850000000000) (29547382563734969636301) := rfl
  have hInt2 : 0 < (29547382563734969636301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (12912377617 : Int) * 29547382563734969636301 ≤ (346996749850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3647485981652336925283 rfl
  have hInt4 : (346996749850000000000 : Int) * 1099511627776 < ((12912377617 : Int)+1) * 29547382563734969636301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25899896582082632711017 rfl
  have hBridge5 : (rdn q11EdgeS000G039082F03AtanRatio) = N3.frac (12912377617) 1099511627776 := root129_rdn_cert (12912377617 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G039082F03AtanDown = N3.frac (12912377617) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12912377617 : Int) * 1099511627776 = (12912377617 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G039082F03AtanRatio) = q11EdgeS000G039082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G039082F03AtanUp_exact : rup q11EdgeS000G039082F03AtanRatio = q11EdgeS000G039082F03AtanUp := by
  have hBridge1 : q11EdgeS000G039082F03AtanRatio = N3.frac (346996749850000000000) (29547382563734969636301) := rfl
  have hInt2 : 0 < (29547382563734969636301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((12912377618 : Int)-1) * 29547382563734969636301 < (346996749850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3647485981652336925282 rfl
  have hInt4 : (346996749850000000000 : Int) * 1099511627776 ≤ (12912377618 : Int) * 29547382563734969636301 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25899896582082632711018 rfl
  have hBridge5 : (rup q11EdgeS000G039082F03AtanRatio) = N3.frac (12912377618) 1099511627776 := root129_rup_cert (12912377618 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G039082F03AtanUp = N3.frac (6456188809) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12912377618 : Int) * 549755813888 = (6456188809 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G039082F03AtanRatio) = q11EdgeS000G039082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G039082F03AtanH0 : Rat := ((8947084529097454769986650673768062190179741190423548089420142190077809229953703460395998750126184353503325971257356040997093 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G039082F03AtanH1 : Rat := ((2466860898831844178204460542075109903353576012799138321775694609938158572950766649432244441509608123 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G039082F03AtanH2 : Rat := ((1224304409490158821222675511529828467762781445460280945674620858803383227813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G039082F03AtanH3 : Rat := ((144673143450474098126918514266717772162198575582719 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G039082F03AtanH4 : Rat := ((13296683450299404898379735 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G039082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G039082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G039082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G039082F03AtanP1 : Rat := ((166729495724002598689 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G039082F03AtanP2 : Rat := ((27798724744380200840389027018425184518721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G039082F03AtanP3 : Rat := ((4634867358400863929288110735404783981148237451773335770556769 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G039082F03AtanP4 : Rat := ((772769097413816062554968632605393963985197631148258228706296373482916008399475841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G039082F03AtanP5 : Rat := ((128843401922898192846834148357184944806486315120463324282381146290524650146108065261369755509473772449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G039082F03AtanP6 : Rat := ((21481995429969802445874861139838319826376396268928840593953846780699964175030793219450025133021738788734269666964251719361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G039082F03AtanH6_exact : hsum (-q11EdgeS000G039082F03AtanDown ^ 2) 6 0 = q11EdgeS000G039082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G039082F03AtanDown = N3.frac (12912377617) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12912377617 : Int) * (12912377617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (166729495724002598689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanDown) = N3.frac (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F03AtanDown ^ 2) = (q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanDown) := pow_two q11EdgeS000G039082F03AtanDown
  have hBridge8 : (q11EdgeS000G039082F03AtanDown ^ 2) = N3.frac (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082F03AtanDown ^ 2)) = N3.frac (-166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G039082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G039082F03AtanH5_exact : hsum (-q11EdgeS000G039082F03AtanDown ^ 2) 5 1 = q11EdgeS000G039082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G039082F03AtanDown = N3.frac (12912377617) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12912377617 : Int) * (12912377617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (166729495724002598689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanDown) = N3.frac (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F03AtanDown ^ 2) = (q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanDown) := pow_two q11EdgeS000G039082F03AtanDown
  have hBridge8 : (q11EdgeS000G039082F03AtanDown ^ 2) = N3.frac (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082F03AtanDown ^ 2)) = N3.frac (-166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-166729495724002598689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G039082F03AtanDown ^ 2)) * q11EdgeS000G039082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G039082F03AtanDown ^ 2)) * q11EdgeS000G039082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G039082F03AtanDown ^ 2)) * q11EdgeS000G039082F03AtanH6)) = q11EdgeS000G039082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082F03AtanDown ^ 2) 5 0 q11EdgeS000G039082F03AtanH6 q11EdgeS000G039082F03AtanH5 q11EdgeS000G039082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dcf069c9cae6d46f : q11EdgeS000G039082F03AtanH4 = N3.frac (13296683450299404898379735) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G039082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F03AtanH4_exact : hsum (-q11EdgeS000G039082F03AtanDown ^ 2) 4 2 = q11EdgeS000G039082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G039082F03AtanDown = N3.frac (12912377617) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12912377617 : Int) * (12912377617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (166729495724002598689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanDown) = N3.frac (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F03AtanDown ^ 2) = (q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanDown) := pow_two q11EdgeS000G039082F03AtanDown
  have hBridge8 : (q11EdgeS000G039082F03AtanDown ^ 2) = N3.frac (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082F03AtanDown ^ 2)) = N3.frac (-166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082F03AtanH4 = N3.frac (13296683450299404898379735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dcf069c9cae6d46f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-166729495724002598689 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-166729495724002598689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G039082F03AtanDown ^ 2)) * q11EdgeS000G039082F03AtanH5) = N3.frac (-166729495724002598689) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-166729495724002598689 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296683450299404898379735 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G039082F03AtanDown ^ 2)) * q11EdgeS000G039082F03AtanH5)) = N3.frac (13296683450299404898379735) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296683450299404898379735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296683450299404898379735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G039082F03AtanDown ^ 2)) * q11EdgeS000G039082F03AtanH5)) = q11EdgeS000G039082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082F03AtanDown ^ 2) 4 1 q11EdgeS000G039082F03AtanH5 q11EdgeS000G039082F03AtanH4 q11EdgeS000G039082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_07e9a34c68cb0074 : q11EdgeS000G039082F03AtanH3 = N3.frac (144673143450474098126918514266717772162198575582719) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G039082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F03AtanH3_exact : hsum (-q11EdgeS000G039082F03AtanDown ^ 2) 3 3 = q11EdgeS000G039082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G039082F03AtanDown = N3.frac (12912377617) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12912377617 : Int) * (12912377617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (166729495724002598689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanDown) = N3.frac (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F03AtanDown ^ 2) = (q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanDown) := pow_two q11EdgeS000G039082F03AtanDown
  have hBridge8 : (q11EdgeS000G039082F03AtanDown ^ 2) = N3.frac (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082F03AtanDown ^ 2)) = N3.frac (-166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082F03AtanH3 = N3.frac (144673143450474098126918514266717772162198575582719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_07e9a34c68cb0074
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082F03AtanH4 = N3.frac (13296683450299404898379735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dcf069c9cae6d46f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-166729495724002598689 : Int) * (13296683450299404898379735 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-2216949326470110749469167456320969105535167415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082F03AtanDown ^ 2)) * q11EdgeS000G039082F03AtanH4) = N3.frac (-2216949326470110749469167456320969105535167415) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-2216949326470110749469167456320969105535167415 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144673143450474098126918514266717772162198575582719 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G039082F03AtanDown ^ 2)) * q11EdgeS000G039082F03AtanH4)) = N3.frac (144673143450474098126918514266717772162198575582719) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144673143450474098126918514266717772162198575582719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144673143450474098126918514266717772162198575582719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G039082F03AtanDown ^ 2)) * q11EdgeS000G039082F03AtanH4)) = q11EdgeS000G039082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082F03AtanDown ^ 2) 3 2 q11EdgeS000G039082F03AtanH4 q11EdgeS000G039082F03AtanH3 q11EdgeS000G039082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_36e730497557bd05 : q11EdgeS000G039082F03AtanH2 = N3.frac (1224304409490158821222675511529828467762781445460280945674620858803383227813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G039082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F03AtanH2_exact : hsum (-q11EdgeS000G039082F03AtanDown ^ 2) 2 4 = q11EdgeS000G039082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G039082F03AtanDown = N3.frac (12912377617) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12912377617 : Int) * (12912377617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (166729495724002598689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanDown) = N3.frac (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F03AtanDown ^ 2) = (q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanDown) := pow_two q11EdgeS000G039082F03AtanDown
  have hBridge8 : (q11EdgeS000G039082F03AtanDown ^ 2) = N3.frac (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082F03AtanDown ^ 2)) = N3.frac (-166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082F03AtanH2 = N3.frac (1224304409490158821222675511529828467762781445460280945674620858803383227813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_36e730497557bd05
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082F03AtanH3 = N3.frac (144673143450474098126918514266717772162198575582719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_07e9a34c68cb0074
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-166729495724002598689 : Int) * (144673143450474098126918514266717772162198575582719 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-24121280252303835709931297002812741132979014904598460730447738480455391 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082F03AtanDown ^ 2)) * q11EdgeS000G039082F03AtanH3) = N3.frac (-24121280252303835709931297002812741132979014904598460730447738480455391) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-24121280252303835709931297002812741132979014904598460730447738480455391 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224304409490158821222675511529828467762781445460280945674620858803383227813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G039082F03AtanDown ^ 2)) * q11EdgeS000G039082F03AtanH3)) = N3.frac (1224304409490158821222675511529828467762781445460280945674620858803383227813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224304409490158821222675511529828467762781445460280945674620858803383227813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224304409490158821222675511529828467762781445460280945674620858803383227813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G039082F03AtanDown ^ 2)) * q11EdgeS000G039082F03AtanH3)) = q11EdgeS000G039082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082F03AtanDown ^ 2) 2 3 q11EdgeS000G039082F03AtanH3 q11EdgeS000G039082F03AtanH2 q11EdgeS000G039082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8071638db4348429 : q11EdgeS000G039082F03AtanH1 = N3.frac (2466860898831844178204460542075109903353576012799138321775694609938158572950766649432244441509608123) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G039082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F03AtanH1_exact : hsum (-q11EdgeS000G039082F03AtanDown ^ 2) 1 5 = q11EdgeS000G039082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G039082F03AtanDown = N3.frac (12912377617) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12912377617 : Int) * (12912377617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (166729495724002598689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanDown) = N3.frac (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F03AtanDown ^ 2) = (q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanDown) := pow_two q11EdgeS000G039082F03AtanDown
  have hBridge8 : (q11EdgeS000G039082F03AtanDown ^ 2) = N3.frac (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082F03AtanDown ^ 2)) = N3.frac (-166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082F03AtanH1 = N3.frac (2466860898831844178204460542075109903353576012799138321775694609938158572950766649432244441509608123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8071638db4348429
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082F03AtanH2 = N3.frac (1224304409490158821222675511529828467762781445460280945674620858803383227813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_36e730497557bd05
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-166729495724002598689 : Int) * (1224304409490158821222675511529828467762781445460280945674620858803383227813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-204127656806966961789528550722789012547710522795627513138447096505210325873185844276768902137157 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082F03AtanDown ^ 2)) * q11EdgeS000G039082F03AtanH2) = N3.frac (-204127656806966961789528550722789012547710522795627513138447096505210325873185844276768902137157) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-204127656806966961789528550722789012547710522795627513138447096505210325873185844276768902137157 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466860898831844178204460542075109903353576012799138321775694609938158572950766649432244441509608123 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G039082F03AtanDown ^ 2)) * q11EdgeS000G039082F03AtanH2)) = N3.frac (2466860898831844178204460542075109903353576012799138321775694609938158572950766649432244441509608123) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466860898831844178204460542075109903353576012799138321775694609938158572950766649432244441509608123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466860898831844178204460542075109903353576012799138321775694609938158572950766649432244441509608123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G039082F03AtanDown ^ 2)) * q11EdgeS000G039082F03AtanH2)) = q11EdgeS000G039082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082F03AtanDown ^ 2) 1 4 q11EdgeS000G039082F03AtanH2 q11EdgeS000G039082F03AtanH1 q11EdgeS000G039082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dbd0f2681f8449d6 : q11EdgeS000G039082F03AtanH0 = N3.frac (8947084529097454769986650673768062190179741190423548089420142190077809229953703460395998750126184353503325971257356040997093) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G039082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F03AtanH0_exact : hsum (-q11EdgeS000G039082F03AtanDown ^ 2) 0 6 = q11EdgeS000G039082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G039082F03AtanDown = N3.frac (12912377617) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12912377617 : Int) * (12912377617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (166729495724002598689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanDown) = N3.frac (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F03AtanDown ^ 2) = (q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanDown) := pow_two q11EdgeS000G039082F03AtanDown
  have hBridge8 : (q11EdgeS000G039082F03AtanDown ^ 2) = N3.frac (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082F03AtanDown ^ 2)) = N3.frac (-166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082F03AtanH0 = N3.frac (8947084529097454769986650673768062190179741190423548089420142190077809229953703460395998750126184353503325971257356040997093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dbd0f2681f8449d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082F03AtanH1 = N3.frac (2466860898831844178204460542075109903353576012799138321775694609938158572950766649432244441509608123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8071638db4348429
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-166729495724002598689 : Int) * (2466860898831844178204460542075109903353576012799138321775694609938158572950766649432244441509608123 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-411298473683493171109257222373954372689381729711382538092480335534780334651278995722398989493232422078519628214023550747 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082F03AtanDown ^ 2)) * q11EdgeS000G039082F03AtanH1) = N3.frac (-411298473683493171109257222373954372689381729711382538092480335534780334651278995722398989493232422078519628214023550747) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-411298473683493171109257222373954372689381729711382538092480335534780334651278995722398989493232422078519628214023550747 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947084529097454769986650673768062190179741190423548089420142190077809229953703460395998750126184353503325971257356040997093 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G039082F03AtanDown ^ 2)) * q11EdgeS000G039082F03AtanH1)) = N3.frac (8947084529097454769986650673768062190179741190423548089420142190077809229953703460395998750126184353503325971257356040997093) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947084529097454769986650673768062190179741190423548089420142190077809229953703460395998750126184353503325971257356040997093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947084529097454769986650673768062190179741190423548089420142190077809229953703460395998750126184353503325971257356040997093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G039082F03AtanDown ^ 2)) * q11EdgeS000G039082F03AtanH1)) = q11EdgeS000G039082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082F03AtanDown ^ 2) 0 5 q11EdgeS000G039082F03AtanH1 q11EdgeS000G039082F03AtanH0 q11EdgeS000G039082F03AtanH1_exact hBridge33
theorem q11EdgeS000G039082F03AtanP0_exact : (q11EdgeS000G039082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G039082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G039082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G039082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_338cea2010be4db2 : q11EdgeS000G039082F03AtanP1 = N3.frac (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G039082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F03AtanP1_exact : (q11EdgeS000G039082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G039082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G039082F03AtanP1 = N3.frac (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_338cea2010be4db2
  have hBridge2 : q11EdgeS000G039082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G039082F03AtanDown = N3.frac (12912377617) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12912377617 : Int) * (12912377617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (166729495724002598689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanDown) = N3.frac (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F03AtanDown ^ 2) = (q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanDown) := pow_two q11EdgeS000G039082F03AtanDown
  have hBridge10 : (q11EdgeS000G039082F03AtanDown ^ 2) = N3.frac (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (166729495724002598689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (166729495724002598689 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F03AtanP0 * (q11EdgeS000G039082F03AtanDown ^ 2)) = N3.frac (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (166729495724002598689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (166729495724002598689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082F03AtanP0 * (q11EdgeS000G039082F03AtanDown ^ 2)) = q11EdgeS000G039082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F03AtanDown ^ 2) 0 q11EdgeS000G039082F03AtanP0 q11EdgeS000G039082F03AtanP1 q11EdgeS000G039082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_77993ffcce5d8e72 : q11EdgeS000G039082F03AtanP2 = N3.frac (27798724744380200840389027018425184518721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G039082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F03AtanP2_exact : (q11EdgeS000G039082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G039082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G039082F03AtanP2 = N3.frac (27798724744380200840389027018425184518721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_77993ffcce5d8e72
  have hBridge2 : q11EdgeS000G039082F03AtanP1 = N3.frac (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_338cea2010be4db2
  have hBridge3 : q11EdgeS000G039082F03AtanDown = N3.frac (12912377617) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12912377617 : Int) * (12912377617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (166729495724002598689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanDown) = N3.frac (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F03AtanDown ^ 2) = (q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanDown) := pow_two q11EdgeS000G039082F03AtanDown
  have hBridge10 : (q11EdgeS000G039082F03AtanDown ^ 2) = N3.frac (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (166729495724002598689 : Int) * (166729495724002598689 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (27798724744380200840389027018425184518721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F03AtanP1 * (q11EdgeS000G039082F03AtanDown ^ 2)) = N3.frac (27798724744380200840389027018425184518721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27798724744380200840389027018425184518721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (27798724744380200840389027018425184518721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082F03AtanP1 * (q11EdgeS000G039082F03AtanDown ^ 2)) = q11EdgeS000G039082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F03AtanDown ^ 2) 1 q11EdgeS000G039082F03AtanP1 q11EdgeS000G039082F03AtanP2 q11EdgeS000G039082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7f4df18569a1b550 : q11EdgeS000G039082F03AtanP3 = N3.frac (4634867358400863929288110735404783981148237451773335770556769) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G039082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F03AtanP3_exact : (q11EdgeS000G039082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G039082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G039082F03AtanP3 = N3.frac (4634867358400863929288110735404783981148237451773335770556769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7f4df18569a1b550
  have hBridge2 : q11EdgeS000G039082F03AtanP2 = N3.frac (27798724744380200840389027018425184518721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_77993ffcce5d8e72
  have hBridge3 : q11EdgeS000G039082F03AtanDown = N3.frac (12912377617) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12912377617 : Int) * (12912377617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (166729495724002598689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanDown) = N3.frac (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F03AtanDown ^ 2) = (q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanDown) := pow_two q11EdgeS000G039082F03AtanDown
  have hBridge10 : (q11EdgeS000G039082F03AtanDown ^ 2) = N3.frac (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27798724744380200840389027018425184518721 : Int) * (166729495724002598689 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4634867358400863929288110735404783981148237451773335770556769 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F03AtanP2 * (q11EdgeS000G039082F03AtanDown ^ 2)) = N3.frac (4634867358400863929288110735404783981148237451773335770556769) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4634867358400863929288110735404783981148237451773335770556769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4634867358400863929288110735404783981148237451773335770556769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082F03AtanP2 * (q11EdgeS000G039082F03AtanDown ^ 2)) = q11EdgeS000G039082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F03AtanDown ^ 2) 2 q11EdgeS000G039082F03AtanP2 q11EdgeS000G039082F03AtanP3 q11EdgeS000G039082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_49918090832b1ab3 : q11EdgeS000G039082F03AtanP4 = N3.frac (772769097413816062554968632605393963985197631148258228706296373482916008399475841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G039082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F03AtanP4_exact : (q11EdgeS000G039082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G039082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G039082F03AtanP4 = N3.frac (772769097413816062554968632605393963985197631148258228706296373482916008399475841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_49918090832b1ab3
  have hBridge2 : q11EdgeS000G039082F03AtanP3 = N3.frac (4634867358400863929288110735404783981148237451773335770556769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7f4df18569a1b550
  have hBridge3 : q11EdgeS000G039082F03AtanDown = N3.frac (12912377617) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12912377617 : Int) * (12912377617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (166729495724002598689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanDown) = N3.frac (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F03AtanDown ^ 2) = (q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanDown) := pow_two q11EdgeS000G039082F03AtanDown
  have hBridge10 : (q11EdgeS000G039082F03AtanDown ^ 2) = N3.frac (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4634867358400863929288110735404783981148237451773335770556769 : Int) * (166729495724002598689 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (772769097413816062554968632605393963985197631148258228706296373482916008399475841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F03AtanP3 * (q11EdgeS000G039082F03AtanDown ^ 2)) = N3.frac (772769097413816062554968632605393963985197631148258228706296373482916008399475841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (772769097413816062554968632605393963985197631148258228706296373482916008399475841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (772769097413816062554968632605393963985197631148258228706296373482916008399475841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082F03AtanP3 * (q11EdgeS000G039082F03AtanDown ^ 2)) = q11EdgeS000G039082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F03AtanDown ^ 2) 3 q11EdgeS000G039082F03AtanP3 q11EdgeS000G039082F03AtanP4 q11EdgeS000G039082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_87e2ebbf501f4d85 : q11EdgeS000G039082F03AtanP5 = N3.frac (128843401922898192846834148357184944806486315120463324282381146290524650146108065261369755509473772449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G039082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F03AtanP5_exact : (q11EdgeS000G039082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G039082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G039082F03AtanP5 = N3.frac (128843401922898192846834148357184944806486315120463324282381146290524650146108065261369755509473772449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_87e2ebbf501f4d85
  have hBridge2 : q11EdgeS000G039082F03AtanP4 = N3.frac (772769097413816062554968632605393963985197631148258228706296373482916008399475841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_49918090832b1ab3
  have hBridge3 : q11EdgeS000G039082F03AtanDown = N3.frac (12912377617) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12912377617 : Int) * (12912377617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (166729495724002598689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanDown) = N3.frac (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F03AtanDown ^ 2) = (q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanDown) := pow_two q11EdgeS000G039082F03AtanDown
  have hBridge10 : (q11EdgeS000G039082F03AtanDown ^ 2) = N3.frac (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (772769097413816062554968632605393963985197631148258228706296373482916008399475841 : Int) * (166729495724002598689 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (128843401922898192846834148357184944806486315120463324282381146290524650146108065261369755509473772449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F03AtanP4 * (q11EdgeS000G039082F03AtanDown ^ 2)) = N3.frac (128843401922898192846834148357184944806486315120463324282381146290524650146108065261369755509473772449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (128843401922898192846834148357184944806486315120463324282381146290524650146108065261369755509473772449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (128843401922898192846834148357184944806486315120463324282381146290524650146108065261369755509473772449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082F03AtanP4 * (q11EdgeS000G039082F03AtanDown ^ 2)) = q11EdgeS000G039082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F03AtanDown ^ 2) 4 q11EdgeS000G039082F03AtanP4 q11EdgeS000G039082F03AtanP5 q11EdgeS000G039082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2ed1662516cc5774 : q11EdgeS000G039082F03AtanP6 = N3.frac (21481995429969802445874861139838319826376396268928840593953846780699964175030793219450025133021738788734269666964251719361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G039082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F03AtanP6_exact : (q11EdgeS000G039082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G039082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G039082F03AtanP6 = N3.frac (21481995429969802445874861139838319826376396268928840593953846780699964175030793219450025133021738788734269666964251719361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2ed1662516cc5774
  have hBridge2 : q11EdgeS000G039082F03AtanP5 = N3.frac (128843401922898192846834148357184944806486315120463324282381146290524650146108065261369755509473772449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_87e2ebbf501f4d85
  have hBridge3 : q11EdgeS000G039082F03AtanDown = N3.frac (12912377617) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12912377617 : Int) * (12912377617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (166729495724002598689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanDown) = N3.frac (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F03AtanDown ^ 2) = (q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanDown) := pow_two q11EdgeS000G039082F03AtanDown
  have hBridge10 : (q11EdgeS000G039082F03AtanDown ^ 2) = N3.frac (166729495724002598689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (128843401922898192846834148357184944806486315120463324282381146290524650146108065261369755509473772449 : Int) * (166729495724002598689 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (21481995429969802445874861139838319826376396268928840593953846780699964175030793219450025133021738788734269666964251719361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F03AtanP5 * (q11EdgeS000G039082F03AtanDown ^ 2)) = N3.frac (21481995429969802445874861139838319826376396268928840593953846780699964175030793219450025133021738788734269666964251719361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21481995429969802445874861139838319826376396268928840593953846780699964175030793219450025133021738788734269666964251719361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (21481995429969802445874861139838319826376396268928840593953846780699964175030793219450025133021738788734269666964251719361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082F03AtanP5 * (q11EdgeS000G039082F03AtanDown ^ 2)) = q11EdgeS000G039082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F03AtanDown ^ 2) 5 q11EdgeS000G039082F03AtanP5 q11EdgeS000G039082F03AtanP6 q11EdgeS000G039082F03AtanP5_exact hBridge19
def q11EdgeS000G039082F03AtanSeries : QI := ⟨((1815644273270180263300458605397997563419501885919479803605042389430711133407240679008716814367106799720079070922582513399404502166131713941598458164114945002023 : Rat) / (45045 * 2 ^ 520)), ((1815644273410799426749444397729185732613425912184953394609181535101206280924347337319165502678460282273102709155860811092986508300869749266222303774778449147353 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G039082F03AtanShifted : QI := ⟨((1815644273270180263300458605397997563419501885919479803605042389430711133407240679008716814367106799720079070922582513399404502166131713941598458164114945002023 : Rat) / (45045 * 2 ^ 520)), ((1815644273410799426749444397729185732613425912184953394609181535101206280924347337319165502678460282273102709155860811092986508300869749266222303774778449147353 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G039082F03AtanPositive : QI := ⟨((4597643929466460053666761610443052192518595571724507996159137933247174373049534413595925338735105715035473512379062409441948291587794698094745066533807811499684055937395999307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4597643929469142151373023203667246651589227043930662380480043493328806665376128588450356122389351511710634404594166824358291270771016728227998721881332103390718630307988749749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G039082F03AtanValue : QI := ⟨((428549260529 : Rat) / 274877906944), ((857098521059 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_14df833b99182b88 : q11EdgeS000G039082F03AtanSeries.lo = N3.frac (1815644273270180263300458605397997563419501885919479803605042389430711133407240679008716814367106799720079070922582513399404502166131713941598458164114945002023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bfa442a6ffd47846 : q11EdgeS000G039082F03AtanSeries.hi = N3.frac (1815644273410799426749444397729185732613425912184953394609181535101206280924347337319165502678460282273102709155860811092986508300869749266222303774778449147353) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F03AtanSeries_exact : atser q11EdgeS000G039082F03AtanRatio = q11EdgeS000G039082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G039082F03AtanRatio q11EdgeS000G039082F03AtanDown q11EdgeS000G039082F03AtanUp q11EdgeS000G039082F03AtanH0 q11EdgeS000G039082F03AtanP6 q11EdgeS000G039082F03AtanSeries
    q11EdgeS000G039082F03AtanDown_exact q11EdgeS000G039082F03AtanUp_exact q11EdgeS000G039082F03AtanH0_exact q11EdgeS000G039082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082F03AtanDown = N3.frac (12912377617) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G039082F03AtanUp = N3.frac (6456188809) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G039082F03AtanH0 = N3.frac (8947084529097454769986650673768062190179741190423548089420142190077809229953703460395998750126184353503325971257356040997093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dbd0f2681f8449d6
  have hBridge7 : q11EdgeS000G039082F03AtanP6 = N3.frac (21481995429969802445874861139838319826376396268928840593953846780699964175030793219450025133021738788734269666964251719361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2ed1662516cc5774
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (12912377617 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12912377617 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G039082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (12912377617 : Int) * (8947084529097454769986650673768062190179741190423548089420142190077809229953703460395998750126184353503325971257356040997093 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (115528134010924960183645511548760695273940887354077957099551758524118063389250206508272740217489318771791961806318269490370598015267381 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanH0) = N3.frac (115528134010924960183645511548760695273940887354077957099551758524118063389250206508272740217489318771791961806318269490370598015267381) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (12912377617 : Int) * (21481995429969802445874861139838319826376396268928840593953846780699964175030793219450025133021738788734269666964251719361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (277383636958438368088026410965031427924989905400039073851130636702157725006369484652581873577717347510073075408551248240230741942737 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanP6) = N3.frac (277383636958438368088026410965031427924989905400039073851130636702157725006369484652581873577717347510073075408551248240230741942737) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (277383636958438368088026410965031427924989905400039073851130636702157725006369484652581873577717347510073075408551248240230741942737 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (277383636958438368088026410965031427924989905400039073851130636702157725006369484652581873577717347510073075408551248240230741942737 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanP6) / (13 : Rat)) = N3.frac (277383636958438368088026410965031427924989905400039073851130636702157725006369484652581873577717347510073075408551248240230741942737) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((115528134010924960183645511548760695273940887354077957099551758524118063389250206508272740217489318771791961806318269490370598015267381 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (277383636958438368088026410965031427924989905400039073851130636702157725006369484652581873577717347510073075408551248240230741942737 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1815644273270180263300458605397997563419501885919479803605042389430711133407240679008716814367106799720079070922582513399404502166131713941598458164114945002023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanH0) - ((q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanP6) / (13 : Rat))) = N3.frac (1815644273270180263300458605397997563419501885919479803605042389430711133407240679008716814367106799720079070922582513399404502166131713941598458164114945002023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((115528134010924960183645511548760695273940887354077957099551758524118063389250206508272740217489318771791961806318269490370598015267381 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (277383636958438368088026410965031427924989905400039073851130636702157725006369484652581873577717347510073075408551248240230741942737 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1815644273270180263300460527666601685397392735942507791272837909610755555678022467344029160320141093860607713314966406980622746972544295201748762963156608169433 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanH0) + ((q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanP6) / (13 : Rat))) = N3.frac (1815644273270180263300460527666601685397392735942507791272837909610755555678022467344029160320141093860607713314966406980622746972544295201748762963156608169433) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6456188809 : Int) * 1099511627776 - (12912377617 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G039082F03AtanUp - q11EdgeS000G039082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1815644273270180263300460527666601685397392735942507791272837909610755555678022467344029160320141093860607713314966406980622746972544295201748762963156608169433 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1815644273410799426749444397729185732613425912184953394609181535101206280924347337319165502678460282273102709155860811092986508300869749266222303774778449147353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanH0) + ((q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G039082F03AtanUp - q11EdgeS000G039082F03AtanDown)) = N3.frac (1815644273410799426749444397729185732613425912184953394609181535101206280924347337319165502678460282273102709155860811092986508300869749266222303774778449147353) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G039082F03AtanSeries.lo = N3.frac (1815644273270180263300458605397997563419501885919479803605042389430711133407240679008716814367106799720079070922582513399404502166131713941598458164114945002023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14df833b99182b88
  have hBridge52 : q11EdgeS000G039082F03AtanSeries.hi = N3.frac (1815644273410799426749444397729185732613425912184953394609181535101206280924347337319165502678460282273102709155860811092986508300869749266222303774778449147353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bfa442a6ffd47846
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1815644273270180263300458605397997563419501885919479803605042389430711133407240679008716814367106799720079070922582513399404502166131713941598458164114945002023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1815644273270180263300458605397997563419501885919479803605042389430711133407240679008716814367106799720079070922582513399404502166131713941598458164114945002023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanH0) - ((q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanP6) / (13 : Rat))) = q11EdgeS000G039082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1815644273410799426749444397729185732613425912184953394609181535101206280924347337319165502678460282273102709155860811092986508300869749266222303774778449147353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1815644273410799426749444397729185732613425912184953394609181535101206280924347337319165502678460282273102709155860811092986508300869749266222303774778449147353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanH0) + ((q11EdgeS000G039082F03AtanDown * q11EdgeS000G039082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G039082F03AtanUp - q11EdgeS000G039082F03AtanDown)) = q11EdgeS000G039082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_11f8d4188d38f09e : q11EdgeS000G039082F03AtanShifted.lo = N3.frac (1815644273270180263300458605397997563419501885919479803605042389430711133407240679008716814367106799720079070922582513399404502166131713941598458164114945002023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_31f9f26f5860ff0f : q11EdgeS000G039082F03AtanShifted.hi = N3.frac (1815644273410799426749444397729185732613425912184953394609181535101206280924347337319165502678460282273102709155860811092986508300869749266222303774778449147353) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F03AtanShifted_exact : atanS q11EdgeS000G039082F03AtanReduced = q11EdgeS000G039082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G039082F03AtanReduced q11EdgeS000G039082F03AtanRatio q11EdgeS000G039082F03AtanIndex q11EdgeS000G039082F03AtanSeries q11EdgeS000G039082F03AtanShifted
    q11EdgeS000G039082F03AtanIndex_exact q11EdgeS000G039082F03AtanRatio_exact q11EdgeS000G039082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082F03AtanSeries.lo = N3.frac (1815644273270180263300458605397997563419501885919479803605042389430711133407240679008716814367106799720079070922582513399404502166131713941598458164114945002023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14df833b99182b88
  have hBridge5 : q11EdgeS000G039082F03AtanSeries.hi = N3.frac (1815644273410799426749444397729185732613425912184953394609181535101206280924347337319165502678460282273102709155860811092986508300869749266222303774778449147353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bfa442a6ffd47846
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1815644273270180263300458605397997563419501885919479803605042389430711133407240679008716814367106799720079070922582513399404502166131713941598458164114945002023 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1815644273270180263300458605397997563419501885919479803605042389430711133407240679008716814367106799720079070922582513399404502166131713941598458164114945002023 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G039082F03AtanSeries.lo) = N3.frac (1815644273270180263300458605397997563419501885919479803605042389430711133407240679008716814367106799720079070922582513399404502166131713941598458164114945002023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1815644273410799426749444397729185732613425912184953394609181535101206280924347337319165502678460282273102709155860811092986508300869749266222303774778449147353 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1815644273410799426749444397729185732613425912184953394609181535101206280924347337319165502678460282273102709155860811092986508300869749266222303774778449147353 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G039082F03AtanSeries.hi) = N3.frac (1815644273410799426749444397729185732613425912184953394609181535101206280924347337319165502678460282273102709155860811092986508300869749266222303774778449147353) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G039082F03AtanShifted.lo = N3.frac (1815644273270180263300458605397997563419501885919479803605042389430711133407240679008716814367106799720079070922582513399404502166131713941598458164114945002023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11f8d4188d38f09e
  have hBridge17 : q11EdgeS000G039082F03AtanShifted.hi = N3.frac (1815644273410799426749444397729185732613425912184953394609181535101206280924347337319165502678460282273102709155860811092986508300869749266222303774778449147353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31f9f26f5860ff0f
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1815644273270180263300458605397997563419501885919479803605042389430711133407240679008716814367106799720079070922582513399404502166131713941598458164114945002023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1815644273270180263300458605397997563419501885919479803605042389430711133407240679008716814367106799720079070922582513399404502166131713941598458164114945002023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G039082F03AtanSeries.lo) = q11EdgeS000G039082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1815644273410799426749444397729185732613425912184953394609181535101206280924347337319165502678460282273102709155860811092986508300869749266222303774778449147353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1815644273410799426749444397729185732613425912184953394609181535101206280924347337319165502678460282273102709155860811092986508300869749266222303774778449147353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G039082F03AtanSeries.hi) = q11EdgeS000G039082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G039082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c4813c61a93db8df : q11EdgeS000G039082F03AtanPositive.lo = N3.frac (4597643929466460053666761610443052192518595571724507996159137933247174373049534413595925338735105715035473512379062409441948291587794698094745066533807811499684055937395999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c5d214fb5db306ba : q11EdgeS000G039082F03AtanPositive.hi = N3.frac (4597643929469142151373023203667246651589227043930662380480043493328806665376128588450356122389351511710634404594166824358291270771016728227998721881332103390718630307988749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F03AtanPositive_exact : atanP q11EdgeS000G039082F03AtanMagnitude = q11EdgeS000G039082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G039082F03AtanMagnitude q11EdgeS000G039082F03AtanReduced q11EdgeS000G039082F03AtanShifted q11EdgeS000G039082F03AtanPositive
    q11EdgeS000G039082F03AtanReduced_exact q11EdgeS000G039082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082F03AtanMagnitude = N3.frac (29547382563734969636301) (346996749850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt7 : (1 : Int) * 346996749850000000000 < (29547382563734969636301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29200385813884969636300 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G039082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G039082F03AtanShifted.lo = N3.frac (1815644273270180263300458605397997563419501885919479803605042389430711133407240679008716814367106799720079070922582513399404502166131713941598458164114945002023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11f8d4188d38f09e
  have hBridge24 : q11EdgeS000G039082F03AtanShifted.hi = N3.frac (1815644273410799426749444397729185732613425912184953394609181535101206280924347337319165502678460282273102709155860811092986508300869749266222303774778449147353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31f9f26f5860ff0f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1815644273410799426749444397729185732613425912184953394609181535101206280924347337319165502678460282273102709155860811092986508300869749266222303774778449147353 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4597643929466460053666761610443052192518595571724507996159137933247174373049534413595925338735105715035473512379062409441948291587794698094745066533807811499684055937395999307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G039082F03AtanShifted.hi) = N3.frac (4597643929466460053666761610443052192518595571724507996159137933247174373049534413595925338735105715035473512379062409441948291587794698094745066533807811499684055937395999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1815644273270180263300458605397997563419501885919479803605042389430711133407240679008716814367106799720079070922582513399404502166131713941598458164114945002023 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4597643929469142151373023203667246651589227043930662380480043493328806665376128588450356122389351511710634404594166824358291270771016728227998721881332103390718630307988749749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G039082F03AtanShifted.lo) = N3.frac (4597643929469142151373023203667246651589227043930662380480043493328806665376128588450356122389351511710634404594166824358291270771016728227998721881332103390718630307988749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G039082F03AtanPositive.lo = N3.frac (4597643929466460053666761610443052192518595571724507996159137933247174373049534413595925338735105715035473512379062409441948291587794698094745066533807811499684055937395999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4813c61a93db8df
  have hBridge46 : q11EdgeS000G039082F03AtanPositive.hi = N3.frac (4597643929469142151373023203667246651589227043930662380480043493328806665376128588450356122389351511710634404594166824358291270771016728227998721881332103390718630307988749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5d214fb5db306ba
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4597643929466460053666761610443052192518595571724507996159137933247174373049534413595925338735105715035473512379062409441948291587794698094745066533807811499684055937395999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4597643929466460053666761610443052192518595571724507996159137933247174373049534413595925338735105715035473512379062409441948291587794698094745066533807811499684055937395999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G039082F03AtanShifted.hi) = q11EdgeS000G039082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4597643929469142151373023203667246651589227043930662380480043493328806665376128588450356122389351511710634404594166824358291270771016728227998721881332103390718630307988749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4597643929469142151373023203667246651589227043930662380480043493328806665376128588450356122389351511710634404594166824358291270771016728227998721881332103390718630307988749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G039082F03AtanShifted.lo) = q11EdgeS000G039082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G039082F03AtanValue_exact : atanI q11EdgeS000G039082F03AtanArgument = q11EdgeS000G039082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G039082F03AtanArgument q11EdgeS000G039082F03AtanMagnitude q11EdgeS000G039082F03AtanPositive q11EdgeS000G039082F03AtanValue
    q11EdgeS000G039082F03AtanMagnitude_exact q11EdgeS000G039082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082F03AtanArgument = N3.frac (29547382563734969636301) (346996749850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt7 : (0 : Int) * 346996749850000000000 ≤ (29547382563734969636301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29547382563734969636301 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G039082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G039082F03AtanPositive.lo = N3.frac (4597643929466460053666761610443052192518595571724507996159137933247174373049534413595925338735105715035473512379062409441948291587794698094745066533807811499684055937395999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4813c61a93db8df
  have hBridge10 : q11EdgeS000G039082F03AtanPositive.hi = N3.frac (4597643929469142151373023203667246651589227043930662380480043493328806665376128588450356122389351511710634404594166824358291270771016728227998721881332103390718630307988749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5d214fb5db306ba
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1714197042116 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4597643929466460053666761610443052192518595571724507996159137933247174373049534413595925338735105715035473512379062409441948291587794698094745066533807811499684055937395999307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2865756836627293514750537244746280738815914661137200787905223773439411179323188940541514404885671539041445150328631701746421322322288484175694978894589999040112748749737951232 rfl
  have hInt13 : (4597643929466460053666761610443052192518595571724507996159137933247174373049534413595925338735105715035473512379062409441948291587794698094745066533807811499684055937395999307 : Int) * 1099511627776 < ((1714197042116 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 83240762026340695944345353125703337416058158142996280940273420078395757857782365952823621290735516135788663401887166225782504099899666426048691610678839359887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G039082F03AtanPositive.lo) = N3.frac (1714197042116) 1099511627776 := root129_rdn_cert (1714197042116 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1714197042118 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4597643929469142151373023203667246651589227043930662380480043493328806665376128588450356122389351511710634404594166824358291270771016728227998721881332103390718630307988749749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2865756852839619577660876445984114824188050791694968430784215755021439650496976415650265854621345789990152915070476740627954796137149111832472457202503247545878453218101428223 rfl
  have hInt17 : (4597643929469142151373023203667246651589227043930662380480043493328806665376128588450356122389351511710634404594166824358291270771016728227998721881332103390718630307988749749 : Int) * 1099511627776 ≤ (1714197042118 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 83240745814014633034006151887869252043922027585228638061281438496367286683994890844072171555061265187080898660042127344249030285039038769271213302765590854121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G039082F03AtanPositive.hi) = N3.frac (1714197042118) 1099511627776 := root129_rup_cert (1714197042118 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G039082F03AtanValue.lo = N3.frac (428549260529) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G039082F03AtanValue.hi = N3.frac (857098521059) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1714197042116 : Int) * 274877906944 = (428549260529 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G039082F03AtanPositive.lo) = q11EdgeS000G039082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1714197042118 : Int) * 549755813888 = (857098521059 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G039082F03AtanPositive.hi) = q11EdgeS000G039082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G039082F03 : EV := ⟨⟨((2577211960599 : Rat) / 549755813888), ((5154423921205 : Rat) / 1099511627776)⟩, ⟨((3904823645701 : Rat) / 2199023255552), ((3904823645703 : Rat) / 2199023255552)⟩, ⟨((428549260529 : Rat) / 274877906944), ((857098521059 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G039082F03AtU_exact : edge q11EdgeS000G039082F03U q11EdgeS000G039082Y = q11EdgeS000G039082F03 := by
  refine q11Edge082_exact q11EdgeS000G039082F03U q11EdgeS000G039082Y q11EdgeS000G039082F03LogArgument q11EdgeS000G039082F03AtanArgument q11EdgeS000G039082F03LogValue q11EdgeS000G039082F03AtanValue q11EdgeS000G039082F03
    q11EdgeS000G039082F03LogArgument_exact q11EdgeS000G039082F03AtanArgument_exact q11EdgeS000G039082F03LogValue_exact q11EdgeS000G039082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082F03U = N3.frac (29547382563734969636301) (5004592084224422245000) := rfl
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
  have hInt18 : (0 : Int) * 5004592084224422245000 ≤ (29547382563734969636301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29547382563734969636301 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G039082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000918416844884449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000918416844884448 rfl
  have hInt22 : (0 : Int) * 1000918416844884449 ≤ (69399349970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69399349970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G039082F03LogValue.lo = N3.frac (3904823645701) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G039082F03LogValue.hi = N3.frac (3904823645703) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3904823645701 : Int) * (2199023255552 : Int) = (3904823645701 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F03LogValue.lo) = N3.frac (3904823645701) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3904823645703 : Int) * (2199023255552 : Int) = (3904823645703 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F03LogValue.hi) = N3.frac (3904823645703) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G039082F03AtanValue.lo = N3.frac (428549260529) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G039082F03AtanValue.hi = N3.frac (857098521059) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3904823645701 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1705800390149 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F03LogValue.lo) - (1 : Rat)) = N3.frac (1705800390149) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11005214377760957986186188554240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29547382563734969636301 : Int) * (1705800390149 : Int) * (11005214377760957986186188554240000 : Int) = (50401936705100871064236914433198849 : Int) * 5004592084224422245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F03LogValue.lo) - (1 : Rat))) = N3.frac (50401936705100871064236914433198849) (11005214377760957986186188554240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2149455933156437106676989952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (69399349970000000 : Int) * (428549260529 : Int) * (2149455933156437106676989952 : Int) = (232351875865912330735390625 : Int) * 1000918416844884449 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G039082Y * q11EdgeS000G039082F03AtanValue.lo) = N3.frac (232351875865912330735390625) (2149455933156437106676989952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11005214377760957986186188554240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2149455933156437106676989952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11005214377760957986186188554240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((50401936705100871064236914433198849 : Int) * 2149455933156437106676989952 + (232351875865912330735390625 : Int) * 11005214377760957986186188554240000) * (11005214377760957986186188554240000 : Int) = (51591578309534342197602114433198849 : Int) * 11005214377760957986186188554240000 * 2149455933156437106676989952 := rfl
  have hBridge57 : ((q11EdgeS000G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082F03AtanValue.lo)) = N3.frac (51591578309534342197602114433198849) (11005214377760957986186188554240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3904823645703 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1705800390151 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F03LogValue.hi) - (1 : Rat)) = N3.frac (1705800390151) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11005214377760957986186188554240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29547382563734969636301 : Int) * (1705800390151 : Int) * (11005214377760957986186188554240000 : Int) = (50401936705159965829364384372471451 : Int) * 5004592084224422245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F03LogValue.hi) - (1 : Rat))) = N3.frac (50401936705159965829364384372471451) (11005214377760957986186188554240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4298911866312874213353979904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (69399349970000000 : Int) * (857098521059 : Int) * (4298911866312874213353979904 : Int) = (464703751732366843892421875 : Int) * 1000918416844884449 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G039082Y * q11EdgeS000G039082F03AtanValue.hi) = N3.frac (464703751732366843892421875) (4298911866312874213353979904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11005214377760957986186188554240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4298911866312874213353979904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11005214377760957986186188554240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((50401936705159965829364384372471451 : Int) * 4298911866312874213353979904 + (464703751732366843892421875 : Int) * 11005214377760957986186188554240000) * (11005214377760957986186188554240000 : Int) = (51591578309594824949728984372471451 : Int) * 11005214377760957986186188554240000 * 4298911866312874213353979904 := rfl
  have hBridge77 : ((q11EdgeS000G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082F03AtanValue.hi)) = N3.frac (51591578309594824949728984372471451) (11005214377760957986186188554240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11005214377760957986186188554240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5154423921198 : Int) * 11005214377760957986186188554240000 ≤ (51591578309534342197602114433198849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5834259588158359369962769900109824 rfl
  have hInt80 : (51591578309534342197602114433198849 : Int) * 1099511627776 < ((5154423921198 : Int)+1) * 11005214377760957986186188554240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5170954789602598616223418654130175 rfl
  have hBridge81 : (rdn ((q11EdgeS000G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082F03AtanValue.lo))) = N3.frac (5154423921198) 1099511627776 := root129_rdn_cert (5154423921198 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11005214377760957986186188554240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5154423921205 : Int)-1) * 11005214377760957986186188554240000 < (51591578309594824949728984372471451 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6304462564979704450306532993662975 rfl
  have hInt84 : (51591578309594824949728984372471451 : Int) * 1099511627776 ≤ (5154423921205 : Int) * 11005214377760957986186188554240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4700751812781253535879655560577024 rfl
  have hBridge85 : (rup ((q11EdgeS000G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082F03AtanValue.hi))) = N3.frac (5154423921205) 1099511627776 := root129_rup_cert (5154423921205 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G039082F03.g.lo = N3.frac (2577211960599) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5154423921198 : Int) * 549755813888 = (2577211960599 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082F03AtanValue.lo))) = q11EdgeS000G039082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G039082F03.g.hi = N3.frac (5154423921205) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5154423921205 : Int) * 1099511627776 = (5154423921205 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082F03AtanValue.hi))) = q11EdgeS000G039082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G039082F03.l.lo = N3.frac (3904823645701) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3904823645701 : Int) * 2199023255552 = (3904823645701 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F03LogValue.lo) = q11EdgeS000G039082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G039082F03.l.hi = N3.frac (3904823645703) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3904823645703 : Int) * 2199023255552 = (3904823645703 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F03LogValue.hi) = q11EdgeS000G039082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G039082F03.a.lo = N3.frac (428549260529) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (428549260529 : Int) * 274877906944 = (428549260529 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G039082F03AtanValue.lo = q11EdgeS000G039082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G039082F03.a.hi = N3.frac (857098521059) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (857098521059 : Int) * 549755813888 = (857098521059 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G039082F03AtanValue.hi = q11EdgeS000G039082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G039082F03_exact : edge (q11EdgeS000G039082X + frequencyEdge 3) q11EdgeS000G039082Y = q11EdgeS000G039082F03 := by
  rw [q11EdgeS000G039082F03U_exact]
  exact q11EdgeS000G039082F03AtU_exact

end Li2Lean.P0.Q11Data
end
