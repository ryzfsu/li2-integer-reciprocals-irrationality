/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G009.Coordinates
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
def q11EdgeS003G009082F03U : Rat := ((29710173949223602584621 : Rat) / 5053189428987880645000)
def q11EdgeS003G009082F03LogArgument : Rat := ((884089089515901522422344302592507191465713641 : Rat) / 25534723405234863247855550288765616025000000)
def q11EdgeS003G009082F03AtanArgument : Rat := ((29710173949223602584621 : Rat) / 1180954454150000000000)
theorem q11EdgeS003G009082F03U_exact : q11EdgeS003G009082X + frequencyEdge 3 = q11EdgeS003G009082F03U := by
  have hBridge1 : q11EdgeS003G009082X = N3.frac (12024010947766020327121) (5053189428987880645000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024010947766020327121 : Int) * 2 + (7 : Int) * 5053189428987880645000) * (5053189428987880645000 : Int) = (29710173949223602584621 : Int) * 5053189428987880645000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G009082X + frequencyEdge 3) = N3.frac (29710173949223602584621) (5053189428987880645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G009082F03U = N3.frac (29710173949223602584621) (5053189428987880645000) := rfl
  have hInt9 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29710173949223602584621 : Int) * 5053189428987880645000 = (29710173949223602584621 : Int) * 5053189428987880645000 := rfl
  have hBridge12 : (q11EdgeS003G009082X + frequencyEdge 3) = q11EdgeS003G009082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G009082F03LogArgument_exact : q11EdgeS003G009082F03U ^ 2 + q11EdgeS003G009082Y ^ 2 = q11EdgeS003G009082F03LogArgument := by
  have hBridge1 : q11EdgeS003G009082F03U = N3.frac (29710173949223602584621) (5053189428987880645000) := rfl
  have hInt2 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29710173949223602584621 : Int) * (29710173949223602584621 : Int) * (25534723405234863247855550288765616025000000 : Int) = (882694436093124797970121802592507191465713641 : Int) * 5053189428987880645000 * 5053189428987880645000 := rfl
  have hBridge6 : (q11EdgeS003G009082F03U * q11EdgeS003G009082F03U) = N3.frac (882694436093124797970121802592507191465713641) (25534723405234863247855550288765616025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F03U ^ 2) = (q11EdgeS003G009082F03U * q11EdgeS003G009082F03U) := pow_two q11EdgeS003G009082F03U
  have hBridge8 : (q11EdgeS003G009082F03U ^ 2) = N3.frac (882694436093124797970121802592507191465713641) (25534723405234863247855550288765616025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082Y = N3.frac (236190890830000000) (1010637885797576129) := rfl
  have hInt10 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1021388936209394529914222011550624641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (236190890830000000 : Int) * (236190890830000000 : Int) * (1021388936209394529914222011550624641 : Int) = (55786136911068978088900000000000000 : Int) * 1010637885797576129 * 1010637885797576129 := rfl
  have hBridge14 : (q11EdgeS003G009082Y * q11EdgeS003G009082Y) = N3.frac (55786136911068978088900000000000000) (1021388936209394529914222011550624641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G009082Y ^ 2) = (q11EdgeS003G009082Y * q11EdgeS003G009082Y) := pow_two q11EdgeS003G009082Y
  have hBridge16 : (q11EdgeS003G009082Y ^ 2) = N3.frac (55786136911068978088900000000000000) (1021388936209394529914222011550624641) := hBridge15.trans hBridge14
  have hInt17 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1021388936209394529914222011550624641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((882694436093124797970121802592507191465713641 : Int) * 1021388936209394529914222011550624641 + (55786136911068978088900000000000000 : Int) * 25534723405234863247855550288765616025000000) * (25534723405234863247855550288765616025000000 : Int) = (884089089515901522422344302592507191465713641 : Int) * 25534723405234863247855550288765616025000000 * 1021388936209394529914222011550624641 := rfl
  have hBridge21 : ((q11EdgeS003G009082F03U ^ 2) + (q11EdgeS003G009082Y ^ 2)) = N3.frac (884089089515901522422344302592507191465713641) (25534723405234863247855550288765616025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G009082F03LogArgument = N3.frac (884089089515901522422344302592507191465713641) (25534723405234863247855550288765616025000000) := rfl
  have hInt23 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (884089089515901522422344302592507191465713641 : Int) * 25534723405234863247855550288765616025000000 = (884089089515901522422344302592507191465713641 : Int) * 25534723405234863247855550288765616025000000 := rfl
  have hBridge26 : ((q11EdgeS003G009082F03U ^ 2) + (q11EdgeS003G009082Y ^ 2)) = q11EdgeS003G009082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G009082F03AtanArgument_exact : q11EdgeS003G009082F03U / q11EdgeS003G009082Y = q11EdgeS003G009082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G009082F03U = N3.frac (29710173949223602584621) (5053189428987880645000) := rfl
  have hBridge2 : q11EdgeS003G009082Y = N3.frac (236190890830000000) (1010637885797576129) := rfl
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (236190890830000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29710173949223602584621 : Int) * 1010637885797576129 * (1180954454150000000000 : Int) = (29710173949223602584621 : Int) * 5053189428987880645000 * (236190890830000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G009082F03U / q11EdgeS003G009082Y) = N3.frac (29710173949223602584621) (1180954454150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G009082F03AtanArgument = N3.frac (29710173949223602584621) (1180954454150000000000) := rfl
  have hInt10 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29710173949223602584621 : Int) * 1180954454150000000000 = (29710173949223602584621 : Int) * 1180954454150000000000 := rfl
  have hBridge13 : (q11EdgeS003G009082F03U / q11EdgeS003G009082Y) = q11EdgeS003G009082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G009082F03LogK : Int := 5
def q11EdgeS003G009082F03LogDown : Rat := ((1189637707355 : Rat) / 1099511627776)
def q11EdgeS003G009082F03LogUp : Rat := ((297409426839 : Rat) / 274877906944)
def q11EdgeS003G009082F03LogY : Rat := ((90126079579 : Rat) / 2289149335131)
theorem q11EdgeS003G009082F03LogK_exact : logRed q11EdgeS003G009082F03LogArgument = q11EdgeS003G009082F03LogK := by
  have hBridge1 : q11EdgeS003G009082F03LogArgument = N3.frac (884089089515901522422344302592507191465713641) (25534723405234863247855550288765616025000000) := rfl
  have hInt2 : (25534723405234863247855550288765616025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7869938431812536860811974886468635761448039 : Int) * 884089089515901522422344302592507191465713641 + (272480989604177456340810196051284462603599627 : Int) * 25534723405234863247855550288765616025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G009082F03LogArgument.num = (884089089515901522422344302592507191465713641 : Int) ∧ q11EdgeS003G009082F03LogArgument.den = (25534723405234863247855550288765616025000000 : Nat) := N3.canonical hInt2 (-7869938431812536860811974886468635761448039) (272480989604177456340810196051284462603599627) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 884089089515901522422344302592507191465713641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (884089089515901522422344302592507191465713641 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 884089089515901522422344302592507191465713641 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25534723405234863247855550288765616025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25534723405234863247855550288765616025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25534723405234863247855550288765616025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (817111148967515623931377609240499712800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (884089089515901522422344302592507191465713641 : Int) * 1 * (817111148967515623931377609240499712800000000 : Int) = (884089089515901522422344302592507191465713641 : Int) * 25534723405234863247855550288765616025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G009082F03LogArgument / pow2z (5 : Int)) = N3.frac (884089089515901522422344302592507191465713641) (817111148967515623931377609240499712800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (817111148967515623931377609240499712800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 817111148967515623931377609240499712799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (884089089515901522422344302592507191465713641 : Int) * 3 ≤ (4 : Int) * 817111148967515623931377609240499712800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 616177327322357928458477529184477276802859077 rfl
  have hBridge42 : (q11EdgeS003G009082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (817111148967515623931377609240499712800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 817111148967515623931377609240499712799999999 rfl
  have hInt45 : (2 : Int) * 817111148967515623931377609240499712800000000 ≤ (884089089515901522422344302592507191465713641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1018044970612673319404277689296522148797140923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G009082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G009082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G009082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 884089089515901522422344302592507191465713641 : Int) - (Nat.log2 25534723405234863247855550288765616025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G009082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G009082F03LogDown_exact : rdn (q11EdgeS003G009082F03LogArgument / pow2z q11EdgeS003G009082F03LogK) = q11EdgeS003G009082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G009082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G009082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G009082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F03LogArgument = N3.frac (884089089515901522422344302592507191465713641) (25534723405234863247855550288765616025000000) := rfl
  have hInt10 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (817111148967515623931377609240499712800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (884089089515901522422344302592507191465713641 : Int) * 1 * (817111148967515623931377609240499712800000000 : Int) = (884089089515901522422344302592507191465713641 : Int) * 25534723405234863247855550288765616025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F03LogArgument / pow2z q11EdgeS003G009082F03LogK) = N3.frac (884089089515901522422344302592507191465713641) (817111148967515623931377609240499712800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (817111148967515623931377609240499712800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1189637707355 : Int) * 817111148967515623931377609240499712800000000 ≤ (884089089515901522422344302592507191465713641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 705496530841915793757937759524953065397692416 rfl
  have hInt18 : (884089089515901522422344302592507191465713641 : Int) * 1099511627776 < ((1189637707355 : Int)+1) * 817111148967515623931377609240499712800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111614618125599830173439849715546647402307583 rfl
  have hBridge19 : (rdn (q11EdgeS003G009082F03LogArgument / pow2z q11EdgeS003G009082F03LogK)) = N3.frac (1189637707355) 1099511627776 := root129_rdn_cert (1189637707355 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G009082F03LogDown = N3.frac (1189637707355) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1189637707355 : Int) * 1099511627776 = (1189637707355 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G009082F03LogArgument / pow2z q11EdgeS003G009082F03LogK)) = q11EdgeS003G009082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G009082F03LogUp_exact : rup (q11EdgeS003G009082F03LogArgument / pow2z q11EdgeS003G009082F03LogK) = q11EdgeS003G009082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G009082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G009082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G009082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F03LogArgument = N3.frac (884089089515901522422344302592507191465713641) (25534723405234863247855550288765616025000000) := rfl
  have hInt10 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (817111148967515623931377609240499712800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (884089089515901522422344302592507191465713641 : Int) * 1 * (817111148967515623931377609240499712800000000 : Int) = (884089089515901522422344302592507191465713641 : Int) * 25534723405234863247855550288765616025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F03LogArgument / pow2z q11EdgeS003G009082F03LogK) = N3.frac (884089089515901522422344302592507191465713641) (817111148967515623931377609240499712800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (817111148967515623931377609240499712800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1189637707356 : Int)-1) * 817111148967515623931377609240499712800000000 < (884089089515901522422344302592507191465713641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 705496530841915793757937759524953065397692415 rfl
  have hInt18 : (884089089515901522422344302592507191465713641 : Int) * 1099511627776 ≤ (1189637707356 : Int) * 817111148967515623931377609240499712800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111614618125599830173439849715546647402307584 rfl
  have hBridge19 : (rup (q11EdgeS003G009082F03LogArgument / pow2z q11EdgeS003G009082F03LogK)) = N3.frac (1189637707356) 1099511627776 := root129_rup_cert (1189637707356 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G009082F03LogUp = N3.frac (297409426839) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1189637707356 : Int) * 274877906944 = (297409426839 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G009082F03LogArgument / pow2z q11EdgeS003G009082F03LogK)) = q11EdgeS003G009082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G009082F03LogY_exact : logCoordinate q11EdgeS003G009082F03LogDown = q11EdgeS003G009082F03LogY := by
  have hBridge1 : q11EdgeS003G009082F03LogDown = N3.frac (1189637707355) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1189637707355 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (90126079579 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G009082F03LogDown - (1 : Rat)) = N3.frac (90126079579) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1189637707355 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2289149335131 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G009082F03LogDown + (1 : Rat)) = N3.frac (2289149335131) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2289149335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2289149335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90126079579 : Int) * 1099511627776 * (2289149335131 : Int) = (90126079579 : Int) * 1099511627776 * (2289149335131 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G009082F03LogDown - (1 : Rat)) / (q11EdgeS003G009082F03LogDown + (1 : Rat))) = N3.frac (90126079579) (2289149335131) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G009082F03LogDown = ((q11EdgeS003G009082F03LogDown - (1 : Rat)) / (q11EdgeS003G009082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G009082F03LogDown = N3.frac (90126079579) (2289149335131) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G009082F03LogY = N3.frac (90126079579) (2289149335131) := rfl
  have hInt23 : (2289149335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2289149335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90126079579 : Int) * 2289149335131 = (90126079579 : Int) * 2289149335131 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G009082F03LogDown = q11EdgeS003G009082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G009082F03LogH0 : Rat := ((507347207938664948320416140860408867841293115128285392515609372282482707453235560130289824664955297427890892656577240284726244 : Rat) / 507084957420358953903305105009359859260406668015882555109747242540685281336302182070441154021902302201631434054209495557147795)
def q11EdgeS003G009082F03LogH1 : Rat := ((32286085702186546557405334583156632024030306693732334176969607537613922043401186443911897905022684089 : Rat) / 96768158598442470028695061338638104186953222490186573724495568437750753545844547554259279740659067595)
def q11EdgeS003G009082F03LogH2 : Rat := ((3697391046164932368088014881592335034721665168461189617567504947897305752864 : Rat) / 18466484523954756616190157935021223940383508775328673375260309305430017299395)
def q11EdgeS003G009082F03LogH3 : Rat := ((100807273999731416880108370348470328265580138145517 : Rat) / 704800123537639106554359601023441907509564942624639)
def q11EdgeS003G009082F03LogH4 : Rat := ((2137605772437785741704220 : Rat) / 19214083821279230952886257)
def q11EdgeS003G009082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G009082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G009082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G009082F03LogP1 : Rat := ((8122710220280240817241 : Rat) / 5240204678530699350787161)
def q11EdgeS003G009082F03LogP2 : Rat := ((65978421322645078300607780721687903562852081 : Rat) / 27459745072895030125494529910004230162710322439921)
def q11EdgeS003G009082F03LogP3 : Rat := ((535923597195404941656776129562322069856802153554365482788237528521 : Rat) / 143894684602244856749533698194970576158832535911652000326703708873480654281)
def q11EdgeS003G009082F03LogP4 : Rat := ((4353152080228466723490775976267742470831326825692374760014175224524845388954751086030561 : Rat) / 754037599468382883340480997443933279378856279144310964086978455359096780876710760163059322654486241)
def q11EdgeS003G009082F03LogP5 : Rat := ((35359392892505957486366024810743897856064192074263506673533585899527169998448049101766387026152356713341702201 : Rat) / 3951311356522277562882896922150856046184987023500383546309718773044300893529627392756684317053784172999725460162671393951801)
def q11EdgeS003G009082F03LogP6 : Rat := ((287214102030862647446732296781443441826308054230000441604797461772710746411816120813828669931764263429419090905384225612894288447441 : Rat) / 20705680256779523067897704779499687726302076983707138383467526794554013907747645939629437872724317104280904208407748934852426002706001299163843626961)
theorem q11EdgeS003G009082F03LogH6_exact : hsum (q11EdgeS003G009082F03LogY ^ 2) 6 0 = q11EdgeS003G009082F03LogH6 := by
  have hBridge1 : q11EdgeS003G009082F03LogY = N3.frac (90126079579) (2289149335131) := rfl
  have hInt2 : (2289149335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2289149335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5240204678530699350787161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90126079579 : Int) * (90126079579 : Int) * (5240204678530699350787161 : Int) = (8122710220280240817241 : Int) * 2289149335131 * 2289149335131 := rfl
  have hBridge6 : (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogY) = N3.frac (8122710220280240817241) (5240204678530699350787161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F03LogY ^ 2) = (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogY) := pow_two q11EdgeS003G009082F03LogY
  have hBridge8 : (q11EdgeS003G009082F03LogY ^ 2) = N3.frac (8122710220280240817241) (5240204678530699350787161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G009082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G009082F03LogH5_exact : hsum (q11EdgeS003G009082F03LogY ^ 2) 5 1 = q11EdgeS003G009082F03LogH5 := by
  have hBridge1 : q11EdgeS003G009082F03LogY = N3.frac (90126079579) (2289149335131) := rfl
  have hInt2 : (2289149335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2289149335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5240204678530699350787161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90126079579 : Int) * (90126079579 : Int) * (5240204678530699350787161 : Int) = (8122710220280240817241 : Int) * 2289149335131 * 2289149335131 := rfl
  have hBridge6 : (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogY) = N3.frac (8122710220280240817241) (5240204678530699350787161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F03LogY ^ 2) = (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogY) := pow_two q11EdgeS003G009082F03LogY
  have hBridge8 : (q11EdgeS003G009082F03LogY ^ 2) = N3.frac (8122710220280240817241) (5240204678530699350787161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5240204678530699350787161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8122710220280240817241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5240204678530699350787161 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G009082F03LogY ^ 2) * q11EdgeS003G009082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G009082F03LogY ^ 2) * q11EdgeS003G009082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G009082F03LogY ^ 2) * q11EdgeS003G009082F03LogH6)) = q11EdgeS003G009082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082F03LogY ^ 2) 5 0 q11EdgeS003G009082F03LogH6 q11EdgeS003G009082F03LogH5 q11EdgeS003G009082F03LogH6_exact hBridge32
theorem q11EdgeS003G009082F03LogH4_exact : hsum (q11EdgeS003G009082F03LogY ^ 2) 4 2 = q11EdgeS003G009082F03LogH4 := by
  have hBridge1 : q11EdgeS003G009082F03LogY = N3.frac (90126079579) (2289149335131) := rfl
  have hInt2 : (2289149335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2289149335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5240204678530699350787161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90126079579 : Int) * (90126079579 : Int) * (5240204678530699350787161 : Int) = (8122710220280240817241 : Int) * 2289149335131 * 2289149335131 := rfl
  have hBridge6 : (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogY) = N3.frac (8122710220280240817241) (5240204678530699350787161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F03LogY ^ 2) = (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogY) := pow_two q11EdgeS003G009082F03LogY
  have hBridge8 : (q11EdgeS003G009082F03LogY ^ 2) = N3.frac (8122710220280240817241) (5240204678530699350787161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F03LogH4 = N3.frac (2137605772437785741704220) (19214083821279230952886257) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5240204678530699350787161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57642251463837692858658771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8122710220280240817241 : Int) * (1 : Int) * (57642251463837692858658771 : Int) = (8122710220280240817241 : Int) * 5240204678530699350787161 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G009082F03LogY ^ 2) * q11EdgeS003G009082F03LogH5) = N3.frac (8122710220280240817241) (57642251463837692858658771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57642251463837692858658771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19214083821279230952886257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57642251463837692858658771 + (8122710220280240817241 : Int) * 9) * (19214083821279230952886257 : Int) = (2137605772437785741704220 : Int) * 9 * 57642251463837692858658771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G009082F03LogY ^ 2) * q11EdgeS003G009082F03LogH5)) = N3.frac (2137605772437785741704220) (19214083821279230952886257) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19214083821279230952886257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19214083821279230952886257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2137605772437785741704220 : Int) * 19214083821279230952886257 = (2137605772437785741704220 : Int) * 19214083821279230952886257 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G009082F03LogY ^ 2) * q11EdgeS003G009082F03LogH5)) = q11EdgeS003G009082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082F03LogY ^ 2) 4 1 q11EdgeS003G009082F03LogH5 q11EdgeS003G009082F03LogH4 q11EdgeS003G009082F03LogH5_exact hBridge32
theorem q11EdgeS003G009082F03LogH3_exact : hsum (q11EdgeS003G009082F03LogY ^ 2) 3 3 = q11EdgeS003G009082F03LogH3 := by
  have hBridge1 : q11EdgeS003G009082F03LogY = N3.frac (90126079579) (2289149335131) := rfl
  have hInt2 : (2289149335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2289149335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5240204678530699350787161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90126079579 : Int) * (90126079579 : Int) * (5240204678530699350787161 : Int) = (8122710220280240817241 : Int) * 2289149335131 * 2289149335131 := rfl
  have hBridge6 : (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogY) = N3.frac (8122710220280240817241) (5240204678530699350787161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F03LogY ^ 2) = (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogY) := pow_two q11EdgeS003G009082F03LogY
  have hBridge8 : (q11EdgeS003G009082F03LogY ^ 2) = N3.frac (8122710220280240817241) (5240204678530699350787161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F03LogH3 = N3.frac (100807273999731416880108370348470328265580138145517) (704800123537639106554359601023441907509564942624639) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082F03LogH4 = N3.frac (2137605772437785741704220) (19214083821279230952886257) := rfl
  have hInt19 : (5240204678530699350787161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19214083821279230952886257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100685731933948443793479943003348843929937848946377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8122710220280240817241 : Int) * (2137605772437785741704220 : Int) * (100685731933948443793479943003348843929937848946377 : Int) = (17363152254710440946918192160212047948898457020 : Int) * 5240204678530699350787161 * 19214083821279230952886257 := rfl
  have hBridge23 : ((q11EdgeS003G009082F03LogY ^ 2) * q11EdgeS003G009082F03LogH4) = N3.frac (17363152254710440946918192160212047948898457020) (100685731933948443793479943003348843929937848946377) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100685731933948443793479943003348843929937848946377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (704800123537639106554359601023441907509564942624639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 100685731933948443793479943003348843929937848946377 + (17363152254710440946918192160212047948898457020 : Int) * 7) * (704800123537639106554359601023441907509564942624639 : Int) = (100807273999731416880108370348470328265580138145517 : Int) * 7 * 100685731933948443793479943003348843929937848946377 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G009082F03LogY ^ 2) * q11EdgeS003G009082F03LogH4)) = N3.frac (100807273999731416880108370348470328265580138145517) (704800123537639106554359601023441907509564942624639) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (704800123537639106554359601023441907509564942624639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (704800123537639106554359601023441907509564942624639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100807273999731416880108370348470328265580138145517 : Int) * 704800123537639106554359601023441907509564942624639 = (100807273999731416880108370348470328265580138145517 : Int) * 704800123537639106554359601023441907509564942624639 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G009082F03LogY ^ 2) * q11EdgeS003G009082F03LogH4)) = q11EdgeS003G009082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082F03LogY ^ 2) 3 2 q11EdgeS003G009082F03LogH4 q11EdgeS003G009082F03LogH3 q11EdgeS003G009082F03LogH4_exact hBridge32
theorem q11EdgeS003G009082F03LogH2_exact : hsum (q11EdgeS003G009082F03LogY ^ 2) 2 4 = q11EdgeS003G009082F03LogH2 := by
  have hBridge1 : q11EdgeS003G009082F03LogY = N3.frac (90126079579) (2289149335131) := rfl
  have hInt2 : (2289149335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2289149335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5240204678530699350787161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90126079579 : Int) * (90126079579 : Int) * (5240204678530699350787161 : Int) = (8122710220280240817241 : Int) * 2289149335131 * 2289149335131 := rfl
  have hBridge6 : (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogY) = N3.frac (8122710220280240817241) (5240204678530699350787161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F03LogY ^ 2) = (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogY) := pow_two q11EdgeS003G009082F03LogY
  have hBridge8 : (q11EdgeS003G009082F03LogY ^ 2) = N3.frac (8122710220280240817241) (5240204678530699350787161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F03LogH2 = N3.frac (3697391046164932368088014881592335034721665168461189617567504947897305752864) (18466484523954756616190157935021223940383508775328673375260309305430017299395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082F03LogH3 = N3.frac (100807273999731416880108370348470328265580138145517) (704800123537639106554359601023441907509564942624639) := rfl
  have hInt19 : (5240204678530699350787161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (704800123537639106554359601023441907509564942624639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3693296904790951323238031587004244788076701755065734675052061861086003459879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8122710220280240817241 : Int) * (100807273999731416880108370348470328265580138145517 : Int) * (3693296904790951323238031587004244788076701755065734675052061861086003459879 : Int) = (818828274796208969996658917618049328992682679090988503088617362260458597 : Int) * 5240204678530699350787161 * 704800123537639106554359601023441907509564942624639 := rfl
  have hBridge23 : ((q11EdgeS003G009082F03LogY ^ 2) * q11EdgeS003G009082F03LogH3) = N3.frac (818828274796208969996658917618049328992682679090988503088617362260458597) (3693296904790951323238031587004244788076701755065734675052061861086003459879) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3693296904790951323238031587004244788076701755065734675052061861086003459879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18466484523954756616190157935021223940383508775328673375260309305430017299395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3693296904790951323238031587004244788076701755065734675052061861086003459879 + (818828274796208969996658917618049328992682679090988503088617362260458597 : Int) * 5) * (18466484523954756616190157935021223940383508775328673375260309305430017299395 : Int) = (3697391046164932368088014881592335034721665168461189617567504947897305752864 : Int) * 5 * 3693296904790951323238031587004244788076701755065734675052061861086003459879 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G009082F03LogY ^ 2) * q11EdgeS003G009082F03LogH3)) = N3.frac (3697391046164932368088014881592335034721665168461189617567504947897305752864) (18466484523954756616190157935021223940383508775328673375260309305430017299395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18466484523954756616190157935021223940383508775328673375260309305430017299395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18466484523954756616190157935021223940383508775328673375260309305430017299395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3697391046164932368088014881592335034721665168461189617567504947897305752864 : Int) * 18466484523954756616190157935021223940383508775328673375260309305430017299395 = (3697391046164932368088014881592335034721665168461189617567504947897305752864 : Int) * 18466484523954756616190157935021223940383508775328673375260309305430017299395 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G009082F03LogY ^ 2) * q11EdgeS003G009082F03LogH3)) = q11EdgeS003G009082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082F03LogY ^ 2) 2 3 q11EdgeS003G009082F03LogH3 q11EdgeS003G009082F03LogH2 q11EdgeS003G009082F03LogH3_exact hBridge32
theorem q11EdgeS003G009082F03LogH1_exact : hsum (q11EdgeS003G009082F03LogY ^ 2) 1 5 = q11EdgeS003G009082F03LogH1 := by
  have hBridge1 : q11EdgeS003G009082F03LogY = N3.frac (90126079579) (2289149335131) := rfl
  have hInt2 : (2289149335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2289149335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5240204678530699350787161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90126079579 : Int) * (90126079579 : Int) * (5240204678530699350787161 : Int) = (8122710220280240817241 : Int) * 2289149335131 * 2289149335131 := rfl
  have hBridge6 : (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogY) = N3.frac (8122710220280240817241) (5240204678530699350787161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F03LogY ^ 2) = (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogY) := pow_two q11EdgeS003G009082F03LogY
  have hBridge8 : (q11EdgeS003G009082F03LogY ^ 2) = N3.frac (8122710220280240817241) (5240204678530699350787161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F03LogH1 = N3.frac (32286085702186546557405334583156632024030306693732334176969607537613922043401186443911897905022684089) (96768158598442470028695061338638104186953222490186573724495568437750753545844547554259279740659067595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082F03LogH2 = N3.frac (3697391046164932368088014881592335034721665168461189617567504947897305752864) (18466484523954756616190157935021223940383508775328673375260309305430017299395) := rfl
  have hInt19 : (5240204678530699350787161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18466484523954756616190157935021223940383508775328673375260309305430017299395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (96768158598442470028695061338638104186953222490186573724495568437750753545844547554259279740659067595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8122710220280240817241 : Int) * (3697391046164932368088014881592335034721665168461189617567504947897305752864 : Int) * (96768158598442470028695061338638104186953222490186573724495568437750753545844547554259279740659067595 : Int) = (30032836039056547840314136943930628379232530336809602137751391697004194786337259158804658136328224 : Int) * 5240204678530699350787161 * 18466484523954756616190157935021223940383508775328673375260309305430017299395 := rfl
  have hBridge23 : ((q11EdgeS003G009082F03LogY ^ 2) * q11EdgeS003G009082F03LogH2) = N3.frac (30032836039056547840314136943930628379232530336809602137751391697004194786337259158804658136328224) (96768158598442470028695061338638104186953222490186573724495568437750753545844547554259279740659067595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (96768158598442470028695061338638104186953222490186573724495568437750753545844547554259279740659067595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (96768158598442470028695061338638104186953222490186573724495568437750753545844547554259279740659067595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 96768158598442470028695061338638104186953222490186573724495568437750753545844547554259279740659067595 + (30032836039056547840314136943930628379232530336809602137751391697004194786337259158804658136328224 : Int) * 3) * (96768158598442470028695061338638104186953222490186573724495568437750753545844547554259279740659067595 : Int) = (32286085702186546557405334583156632024030306693732334176969607537613922043401186443911897905022684089 : Int) * 3 * 96768158598442470028695061338638104186953222490186573724495568437750753545844547554259279740659067595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G009082F03LogY ^ 2) * q11EdgeS003G009082F03LogH2)) = N3.frac (32286085702186546557405334583156632024030306693732334176969607537613922043401186443911897905022684089) (96768158598442470028695061338638104186953222490186573724495568437750753545844547554259279740659067595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96768158598442470028695061338638104186953222490186573724495568437750753545844547554259279740659067595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96768158598442470028695061338638104186953222490186573724495568437750753545844547554259279740659067595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32286085702186546557405334583156632024030306693732334176969607537613922043401186443911897905022684089 : Int) * 96768158598442470028695061338638104186953222490186573724495568437750753545844547554259279740659067595 = (32286085702186546557405334583156632024030306693732334176969607537613922043401186443911897905022684089 : Int) * 96768158598442470028695061338638104186953222490186573724495568437750753545844547554259279740659067595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G009082F03LogY ^ 2) * q11EdgeS003G009082F03LogH2)) = q11EdgeS003G009082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082F03LogY ^ 2) 1 4 q11EdgeS003G009082F03LogH2 q11EdgeS003G009082F03LogH1 q11EdgeS003G009082F03LogH2_exact hBridge32
theorem q11EdgeS003G009082F03LogH0_exact : hsum (q11EdgeS003G009082F03LogY ^ 2) 0 6 = q11EdgeS003G009082F03LogH0 := by
  have hBridge1 : q11EdgeS003G009082F03LogY = N3.frac (90126079579) (2289149335131) := rfl
  have hInt2 : (2289149335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2289149335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5240204678530699350787161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90126079579 : Int) * (90126079579 : Int) * (5240204678530699350787161 : Int) = (8122710220280240817241 : Int) * 2289149335131 * 2289149335131 := rfl
  have hBridge6 : (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogY) = N3.frac (8122710220280240817241) (5240204678530699350787161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F03LogY ^ 2) = (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogY) := pow_two q11EdgeS003G009082F03LogY
  have hBridge8 : (q11EdgeS003G009082F03LogY ^ 2) = N3.frac (8122710220280240817241) (5240204678530699350787161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F03LogH0 = N3.frac (507347207938664948320416140860408867841293115128285392515609372282482707453235560130289824664955297427890892656577240284726244) (507084957420358953903305105009359859260406668015882555109747242540685281336302182070441154021902302201631434054209495557147795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082F03LogH1 = N3.frac (32286085702186546557405334583156632024030306693732334176969607537613922043401186443911897905022684089) (96768158598442470028695061338638104186953222490186573724495568437750753545844547554259279740659067595) := rfl
  have hInt19 : (5240204678530699350787161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96768158598442470028695061338638104186953222490186573724495568437750753545844547554259279740659067595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (507084957420358953903305105009359859260406668015882555109747242540685281336302182070441154021902302201631434054209495557147795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8122710220280240817241 : Int) * (32286085702186546557405334583156632024030306693732334176969607537613922043401186443911897905022684089 : Int) * (507084957420358953903305105009359859260406668015882555109747242540685281336302182070441154021902302201631434054209495557147795 : Int) = (262250518305994417111035851049008580886447112402837405862129741797426116933378059848670643052995226259458602367744727578449 : Int) * 5240204678530699350787161 * 96768158598442470028695061338638104186953222490186573724495568437750753545844547554259279740659067595 := rfl
  have hBridge23 : ((q11EdgeS003G009082F03LogY ^ 2) * q11EdgeS003G009082F03LogH1) = N3.frac (262250518305994417111035851049008580886447112402837405862129741797426116933378059848670643052995226259458602367744727578449) (507084957420358953903305105009359859260406668015882555109747242540685281336302182070441154021902302201631434054209495557147795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (507084957420358953903305105009359859260406668015882555109747242540685281336302182070441154021902302201631434054209495557147795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (507084957420358953903305105009359859260406668015882555109747242540685281336302182070441154021902302201631434054209495557147795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 507084957420358953903305105009359859260406668015882555109747242540685281336302182070441154021902302201631434054209495557147795 + (262250518305994417111035851049008580886447112402837405862129741797426116933378059848670643052995226259458602367744727578449 : Int) * 1) * (507084957420358953903305105009359859260406668015882555109747242540685281336302182070441154021902302201631434054209495557147795 : Int) = (507347207938664948320416140860408867841293115128285392515609372282482707453235560130289824664955297427890892656577240284726244 : Int) * 1 * 507084957420358953903305105009359859260406668015882555109747242540685281336302182070441154021902302201631434054209495557147795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G009082F03LogY ^ 2) * q11EdgeS003G009082F03LogH1)) = N3.frac (507347207938664948320416140860408867841293115128285392515609372282482707453235560130289824664955297427890892656577240284726244) (507084957420358953903305105009359859260406668015882555109747242540685281336302182070441154021902302201631434054209495557147795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (507084957420358953903305105009359859260406668015882555109747242540685281336302182070441154021902302201631434054209495557147795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (507084957420358953903305105009359859260406668015882555109747242540685281336302182070441154021902302201631434054209495557147795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (507347207938664948320416140860408867841293115128285392515609372282482707453235560130289824664955297427890892656577240284726244 : Int) * 507084957420358953903305105009359859260406668015882555109747242540685281336302182070441154021902302201631434054209495557147795 = (507347207938664948320416140860408867841293115128285392515609372282482707453235560130289824664955297427890892656577240284726244 : Int) * 507084957420358953903305105009359859260406668015882555109747242540685281336302182070441154021902302201631434054209495557147795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G009082F03LogY ^ 2) * q11EdgeS003G009082F03LogH1)) = q11EdgeS003G009082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082F03LogY ^ 2) 0 5 q11EdgeS003G009082F03LogH1 q11EdgeS003G009082F03LogH0 q11EdgeS003G009082F03LogH1_exact hBridge32
theorem q11EdgeS003G009082F03LogP0_exact : (q11EdgeS003G009082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G009082F03LogP0 := by
  have hBridge1 : q11EdgeS003G009082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G009082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G009082F03LogP1_exact : (q11EdgeS003G009082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G009082F03LogP1 := by
  have hBridge1 : q11EdgeS003G009082F03LogP1 = N3.frac (8122710220280240817241) (5240204678530699350787161) := rfl
  have hBridge2 : q11EdgeS003G009082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G009082F03LogY = N3.frac (90126079579) (2289149335131) := rfl
  have hInt4 : (2289149335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2289149335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5240204678530699350787161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90126079579 : Int) * (90126079579 : Int) * (5240204678530699350787161 : Int) = (8122710220280240817241 : Int) * 2289149335131 * 2289149335131 := rfl
  have hBridge8 : (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogY) = N3.frac (8122710220280240817241) (5240204678530699350787161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F03LogY ^ 2) = (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogY) := pow_two q11EdgeS003G009082F03LogY
  have hBridge10 : (q11EdgeS003G009082F03LogY ^ 2) = N3.frac (8122710220280240817241) (5240204678530699350787161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5240204678530699350787161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5240204678530699350787161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8122710220280240817241 : Int) * (5240204678530699350787161 : Int) = (8122710220280240817241 : Int) * 1 * 5240204678530699350787161 := rfl
  have hBridge15 : (q11EdgeS003G009082F03LogP0 * (q11EdgeS003G009082F03LogY ^ 2)) = N3.frac (8122710220280240817241) (5240204678530699350787161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5240204678530699350787161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5240204678530699350787161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8122710220280240817241 : Int) * 5240204678530699350787161 = (8122710220280240817241 : Int) * 5240204678530699350787161 := rfl
  have hBridge19 : (q11EdgeS003G009082F03LogP0 * (q11EdgeS003G009082F03LogY ^ 2)) = q11EdgeS003G009082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F03LogY ^ 2) 0 q11EdgeS003G009082F03LogP0 q11EdgeS003G009082F03LogP1 q11EdgeS003G009082F03LogP0_exact hBridge19
theorem q11EdgeS003G009082F03LogP2_exact : (q11EdgeS003G009082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G009082F03LogP2 := by
  have hBridge1 : q11EdgeS003G009082F03LogP2 = N3.frac (65978421322645078300607780721687903562852081) (27459745072895030125494529910004230162710322439921) := rfl
  have hBridge2 : q11EdgeS003G009082F03LogP1 = N3.frac (8122710220280240817241) (5240204678530699350787161) := rfl
  have hBridge3 : q11EdgeS003G009082F03LogY = N3.frac (90126079579) (2289149335131) := rfl
  have hInt4 : (2289149335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2289149335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5240204678530699350787161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90126079579 : Int) * (90126079579 : Int) * (5240204678530699350787161 : Int) = (8122710220280240817241 : Int) * 2289149335131 * 2289149335131 := rfl
  have hBridge8 : (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogY) = N3.frac (8122710220280240817241) (5240204678530699350787161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F03LogY ^ 2) = (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogY) := pow_two q11EdgeS003G009082F03LogY
  have hBridge10 : (q11EdgeS003G009082F03LogY ^ 2) = N3.frac (8122710220280240817241) (5240204678530699350787161) := hBridge9.trans hBridge8
  have hInt11 : (5240204678530699350787161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5240204678530699350787161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27459745072895030125494529910004230162710322439921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8122710220280240817241 : Int) * (8122710220280240817241 : Int) * (27459745072895030125494529910004230162710322439921 : Int) = (65978421322645078300607780721687903562852081 : Int) * 5240204678530699350787161 * 5240204678530699350787161 := rfl
  have hBridge15 : (q11EdgeS003G009082F03LogP1 * (q11EdgeS003G009082F03LogY ^ 2)) = N3.frac (65978421322645078300607780721687903562852081) (27459745072895030125494529910004230162710322439921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27459745072895030125494529910004230162710322439921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27459745072895030125494529910004230162710322439921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (65978421322645078300607780721687903562852081 : Int) * 27459745072895030125494529910004230162710322439921 = (65978421322645078300607780721687903562852081 : Int) * 27459745072895030125494529910004230162710322439921 := rfl
  have hBridge19 : (q11EdgeS003G009082F03LogP1 * (q11EdgeS003G009082F03LogY ^ 2)) = q11EdgeS003G009082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F03LogY ^ 2) 1 q11EdgeS003G009082F03LogP1 q11EdgeS003G009082F03LogP2 q11EdgeS003G009082F03LogP1_exact hBridge19
theorem q11EdgeS003G009082F03LogP3_exact : (q11EdgeS003G009082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G009082F03LogP3 := by
  have hBridge1 : q11EdgeS003G009082F03LogP3 = N3.frac (535923597195404941656776129562322069856802153554365482788237528521) (143894684602244856749533698194970576158832535911652000326703708873480654281) := rfl
  have hBridge2 : q11EdgeS003G009082F03LogP2 = N3.frac (65978421322645078300607780721687903562852081) (27459745072895030125494529910004230162710322439921) := rfl
  have hBridge3 : q11EdgeS003G009082F03LogY = N3.frac (90126079579) (2289149335131) := rfl
  have hInt4 : (2289149335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2289149335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5240204678530699350787161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90126079579 : Int) * (90126079579 : Int) * (5240204678530699350787161 : Int) = (8122710220280240817241 : Int) * 2289149335131 * 2289149335131 := rfl
  have hBridge8 : (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogY) = N3.frac (8122710220280240817241) (5240204678530699350787161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F03LogY ^ 2) = (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogY) := pow_two q11EdgeS003G009082F03LogY
  have hBridge10 : (q11EdgeS003G009082F03LogY ^ 2) = N3.frac (8122710220280240817241) (5240204678530699350787161) := hBridge9.trans hBridge8
  have hInt11 : (27459745072895030125494529910004230162710322439921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5240204678530699350787161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (143894684602244856749533698194970576158832535911652000326703708873480654281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (65978421322645078300607780721687903562852081 : Int) * (8122710220280240817241 : Int) * (143894684602244856749533698194970576158832535911652000326703708873480654281 : Int) = (535923597195404941656776129562322069856802153554365482788237528521 : Int) * 27459745072895030125494529910004230162710322439921 * 5240204678530699350787161 := rfl
  have hBridge15 : (q11EdgeS003G009082F03LogP2 * (q11EdgeS003G009082F03LogY ^ 2)) = N3.frac (535923597195404941656776129562322069856802153554365482788237528521) (143894684602244856749533698194970576158832535911652000326703708873480654281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (143894684602244856749533698194970576158832535911652000326703708873480654281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (143894684602244856749533698194970576158832535911652000326703708873480654281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (535923597195404941656776129562322069856802153554365482788237528521 : Int) * 143894684602244856749533698194970576158832535911652000326703708873480654281 = (535923597195404941656776129562322069856802153554365482788237528521 : Int) * 143894684602244856749533698194970576158832535911652000326703708873480654281 := rfl
  have hBridge19 : (q11EdgeS003G009082F03LogP2 * (q11EdgeS003G009082F03LogY ^ 2)) = q11EdgeS003G009082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F03LogY ^ 2) 2 q11EdgeS003G009082F03LogP2 q11EdgeS003G009082F03LogP3 q11EdgeS003G009082F03LogP2_exact hBridge19
theorem q11EdgeS003G009082F03LogP4_exact : (q11EdgeS003G009082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G009082F03LogP4 := by
  have hBridge1 : q11EdgeS003G009082F03LogP4 = N3.frac (4353152080228466723490775976267742470831326825692374760014175224524845388954751086030561) (754037599468382883340480997443933279378856279144310964086978455359096780876710760163059322654486241) := rfl
  have hBridge2 : q11EdgeS003G009082F03LogP3 = N3.frac (535923597195404941656776129562322069856802153554365482788237528521) (143894684602244856749533698194970576158832535911652000326703708873480654281) := rfl
  have hBridge3 : q11EdgeS003G009082F03LogY = N3.frac (90126079579) (2289149335131) := rfl
  have hInt4 : (2289149335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2289149335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5240204678530699350787161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90126079579 : Int) * (90126079579 : Int) * (5240204678530699350787161 : Int) = (8122710220280240817241 : Int) * 2289149335131 * 2289149335131 := rfl
  have hBridge8 : (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogY) = N3.frac (8122710220280240817241) (5240204678530699350787161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F03LogY ^ 2) = (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogY) := pow_two q11EdgeS003G009082F03LogY
  have hBridge10 : (q11EdgeS003G009082F03LogY ^ 2) = N3.frac (8122710220280240817241) (5240204678530699350787161) := hBridge9.trans hBridge8
  have hInt11 : (143894684602244856749533698194970576158832535911652000326703708873480654281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5240204678530699350787161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (754037599468382883340480997443933279378856279144310964086978455359096780876710760163059322654486241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (535923597195404941656776129562322069856802153554365482788237528521 : Int) * (8122710220280240817241 : Int) * (754037599468382883340480997443933279378856279144310964086978455359096780876710760163059322654486241 : Int) = (4353152080228466723490775976267742470831326825692374760014175224524845388954751086030561 : Int) * 143894684602244856749533698194970576158832535911652000326703708873480654281 * 5240204678530699350787161 := rfl
  have hBridge15 : (q11EdgeS003G009082F03LogP3 * (q11EdgeS003G009082F03LogY ^ 2)) = N3.frac (4353152080228466723490775976267742470831326825692374760014175224524845388954751086030561) (754037599468382883340480997443933279378856279144310964086978455359096780876710760163059322654486241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (754037599468382883340480997443933279378856279144310964086978455359096780876710760163059322654486241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (754037599468382883340480997443933279378856279144310964086978455359096780876710760163059322654486241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4353152080228466723490775976267742470831326825692374760014175224524845388954751086030561 : Int) * 754037599468382883340480997443933279378856279144310964086978455359096780876710760163059322654486241 = (4353152080228466723490775976267742470831326825692374760014175224524845388954751086030561 : Int) * 754037599468382883340480997443933279378856279144310964086978455359096780876710760163059322654486241 := rfl
  have hBridge19 : (q11EdgeS003G009082F03LogP3 * (q11EdgeS003G009082F03LogY ^ 2)) = q11EdgeS003G009082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F03LogY ^ 2) 3 q11EdgeS003G009082F03LogP3 q11EdgeS003G009082F03LogP4 q11EdgeS003G009082F03LogP3_exact hBridge19
theorem q11EdgeS003G009082F03LogP5_exact : (q11EdgeS003G009082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G009082F03LogP5 := by
  have hBridge1 : q11EdgeS003G009082F03LogP5 = N3.frac (35359392892505957486366024810743897856064192074263506673533585899527169998448049101766387026152356713341702201) (3951311356522277562882896922150856046184987023500383546309718773044300893529627392756684317053784172999725460162671393951801) := rfl
  have hBridge2 : q11EdgeS003G009082F03LogP4 = N3.frac (4353152080228466723490775976267742470831326825692374760014175224524845388954751086030561) (754037599468382883340480997443933279378856279144310964086978455359096780876710760163059322654486241) := rfl
  have hBridge3 : q11EdgeS003G009082F03LogY = N3.frac (90126079579) (2289149335131) := rfl
  have hInt4 : (2289149335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2289149335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5240204678530699350787161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90126079579 : Int) * (90126079579 : Int) * (5240204678530699350787161 : Int) = (8122710220280240817241 : Int) * 2289149335131 * 2289149335131 := rfl
  have hBridge8 : (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogY) = N3.frac (8122710220280240817241) (5240204678530699350787161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F03LogY ^ 2) = (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogY) := pow_two q11EdgeS003G009082F03LogY
  have hBridge10 : (q11EdgeS003G009082F03LogY ^ 2) = N3.frac (8122710220280240817241) (5240204678530699350787161) := hBridge9.trans hBridge8
  have hInt11 : (754037599468382883340480997443933279378856279144310964086978455359096780876710760163059322654486241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5240204678530699350787161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3951311356522277562882896922150856046184987023500383546309718773044300893529627392756684317053784172999725460162671393951801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4353152080228466723490775976267742470831326825692374760014175224524845388954751086030561 : Int) * (8122710220280240817241 : Int) * (3951311356522277562882896922150856046184987023500383546309718773044300893529627392756684317053784172999725460162671393951801 : Int) = (35359392892505957486366024810743897856064192074263506673533585899527169998448049101766387026152356713341702201 : Int) * 754037599468382883340480997443933279378856279144310964086978455359096780876710760163059322654486241 * 5240204678530699350787161 := rfl
  have hBridge15 : (q11EdgeS003G009082F03LogP4 * (q11EdgeS003G009082F03LogY ^ 2)) = N3.frac (35359392892505957486366024810743897856064192074263506673533585899527169998448049101766387026152356713341702201) (3951311356522277562882896922150856046184987023500383546309718773044300893529627392756684317053784172999725460162671393951801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3951311356522277562882896922150856046184987023500383546309718773044300893529627392756684317053784172999725460162671393951801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3951311356522277562882896922150856046184987023500383546309718773044300893529627392756684317053784172999725460162671393951801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35359392892505957486366024810743897856064192074263506673533585899527169998448049101766387026152356713341702201 : Int) * 3951311356522277562882896922150856046184987023500383546309718773044300893529627392756684317053784172999725460162671393951801 = (35359392892505957486366024810743897856064192074263506673533585899527169998448049101766387026152356713341702201 : Int) * 3951311356522277562882896922150856046184987023500383546309718773044300893529627392756684317053784172999725460162671393951801 := rfl
  have hBridge19 : (q11EdgeS003G009082F03LogP4 * (q11EdgeS003G009082F03LogY ^ 2)) = q11EdgeS003G009082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F03LogY ^ 2) 4 q11EdgeS003G009082F03LogP4 q11EdgeS003G009082F03LogP5 q11EdgeS003G009082F03LogP4_exact hBridge19
theorem q11EdgeS003G009082F03LogP6_exact : (q11EdgeS003G009082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G009082F03LogP6 := by
  have hBridge1 : q11EdgeS003G009082F03LogP6 = N3.frac (287214102030862647446732296781443441826308054230000441604797461772710746411816120813828669931764263429419090905384225612894288447441) (20705680256779523067897704779499687726302076983707138383467526794554013907747645939629437872724317104280904208407748934852426002706001299163843626961) := rfl
  have hBridge2 : q11EdgeS003G009082F03LogP5 = N3.frac (35359392892505957486366024810743897856064192074263506673533585899527169998448049101766387026152356713341702201) (3951311356522277562882896922150856046184987023500383546309718773044300893529627392756684317053784172999725460162671393951801) := rfl
  have hBridge3 : q11EdgeS003G009082F03LogY = N3.frac (90126079579) (2289149335131) := rfl
  have hInt4 : (2289149335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2289149335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5240204678530699350787161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90126079579 : Int) * (90126079579 : Int) * (5240204678530699350787161 : Int) = (8122710220280240817241 : Int) * 2289149335131 * 2289149335131 := rfl
  have hBridge8 : (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogY) = N3.frac (8122710220280240817241) (5240204678530699350787161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F03LogY ^ 2) = (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogY) := pow_two q11EdgeS003G009082F03LogY
  have hBridge10 : (q11EdgeS003G009082F03LogY ^ 2) = N3.frac (8122710220280240817241) (5240204678530699350787161) := hBridge9.trans hBridge8
  have hInt11 : (3951311356522277562882896922150856046184987023500383546309718773044300893529627392756684317053784172999725460162671393951801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5240204678530699350787161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20705680256779523067897704779499687726302076983707138383467526794554013907747645939629437872724317104280904208407748934852426002706001299163843626961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35359392892505957486366024810743897856064192074263506673533585899527169998448049101766387026152356713341702201 : Int) * (8122710220280240817241 : Int) * (20705680256779523067897704779499687726302076983707138383467526794554013907747645939629437872724317104280904208407748934852426002706001299163843626961 : Int) = (287214102030862647446732296781443441826308054230000441604797461772710746411816120813828669931764263429419090905384225612894288447441 : Int) * 3951311356522277562882896922150856046184987023500383546309718773044300893529627392756684317053784172999725460162671393951801 * 5240204678530699350787161 := rfl
  have hBridge15 : (q11EdgeS003G009082F03LogP5 * (q11EdgeS003G009082F03LogY ^ 2)) = N3.frac (287214102030862647446732296781443441826308054230000441604797461772710746411816120813828669931764263429419090905384225612894288447441) (20705680256779523067897704779499687726302076983707138383467526794554013907747645939629437872724317104280904208407748934852426002706001299163843626961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20705680256779523067897704779499687726302076983707138383467526794554013907747645939629437872724317104280904208407748934852426002706001299163843626961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20705680256779523067897704779499687726302076983707138383467526794554013907747645939629437872724317104280904208407748934852426002706001299163843626961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (287214102030862647446732296781443441826308054230000441604797461772710746411816120813828669931764263429419090905384225612894288447441 : Int) * 20705680256779523067897704779499687726302076983707138383467526794554013907747645939629437872724317104280904208407748934852426002706001299163843626961 = (287214102030862647446732296781443441826308054230000441604797461772710746411816120813828669931764263429419090905384225612894288447441 : Int) * 20705680256779523067897704779499687726302076983707138383467526794554013907747645939629437872724317104280904208407748934852426002706001299163843626961 := rfl
  have hBridge19 : (q11EdgeS003G009082F03LogP5 * (q11EdgeS003G009082F03LogY ^ 2)) = q11EdgeS003G009082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F03LogY ^ 2) 5 q11EdgeS003G009082F03LogP5 q11EdgeS003G009082F03LogP6 q11EdgeS003G009082F03LogP5_exact hBridge19
def q11EdgeS003G009082F03LogPositive : QI := ⟨((3897239426013 : Rat) / 1099511627776), ((3897239426015 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G009082F03LogPositive_exact : logPos q11EdgeS003G009082F03LogArgument q11EdgeS003G009082F03LogK = q11EdgeS003G009082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G009082F03LogArgument q11EdgeS003G009082F03LogK q11EdgeS003G009082F03LogDown q11EdgeS003G009082F03LogUp q11EdgeS003G009082F03LogY q11EdgeS003G009082F03LogH0 q11EdgeS003G009082F03LogP6 q11EdgeS003G009082F03LogPositive
    q11EdgeS003G009082F03LogDown_exact q11EdgeS003G009082F03LogUp_exact q11EdgeS003G009082F03LogY_exact q11EdgeS003G009082F03LogH0_exact q11EdgeS003G009082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082F03LogDown = N3.frac (1189637707355) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G009082F03LogUp = N3.frac (297409426839) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G009082F03LogY = N3.frac (90126079579) (2289149335131) := rfl
  have hBridge7 : q11EdgeS003G009082F03LogH0 = N3.frac (507347207938664948320416140860408867841293115128285392515609372282482707453235560130289824664955297427890892656577240284726244) (507084957420358953903305105009359859260406668015882555109747242540685281336302182070441154021902302201631434054209495557147795) := rfl
  have hBridge8 : q11EdgeS003G009082F03LogP6 = N3.frac (287214102030862647446732296781443441826308054230000441604797461772710746411816120813828669931764263429419090905384225612894288447441) (20705680256779523067897704779499687726302076983707138383467526794554013907747645939629437872724317104280904208407748934852426002706001299163843626961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1189637707355 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1189637707354 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G009082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2289149335131 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2289149335130 rfl
  have hInt15 : (0 : Int) * 2289149335131 ≤ (90126079579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90126079579 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G009082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2289149335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (507084957420358953903305105009359859260406668015882555109747242540685281336302182070441154021902302201631434054209495557147795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1160793193133746144211113558395614259357879657481236593977659366999470310988113823300654876737098021696702834768703738566431773338952686145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90126079579 : Int) * (507347207938664948320416140860408867841293115128285392515609372282482707453235560130289824664955297427890892656577240284726244 : Int) * (1160793193133746144211113558395614259357879657481236593977659366999470310988113823300654876737098021696702834768703738566431773338952686145 : Int) = (45725214836863577683343747501581283153541677236316658079685061286009273359621684513335140346087718148463708605696027075661442084973771276 : Int) * 2289149335131 * 507084957420358953903305105009359859260406668015882555109747242540685281336302182070441154021902302201631434054209495557147795 := rfl
  have hBridge21 : (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogH0) = N3.frac (45725214836863577683343747501581283153541677236316658079685061286009273359621684513335140346087718148463708605696027075661442084973771276) (1160793193133746144211113558395614259357879657481236593977659366999470310988113823300654876737098021696702834768703738566431773338952686145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160793193133746144211113558395614259357879657481236593977659366999470310988113823300654876737098021696702834768703738566431773338952686145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1160793193133746144211113558395614259357879657481236593977659366999470310988113823300654876737098021696702834768703738566431773338952686145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (45725214836863577683343747501581283153541677236316658079685061286009273359621684513335140346087718148463708605696027075661442084973771276 : Int) * (1160793193133746144211113558395614259357879657481236593977659366999470310988113823300654876737098021696702834768703738566431773338952686145 : Int) = (91450429673727155366687495003162566307083354472633316159370122572018546719243369026670280692175436296927417211392054151322884169947542552 : Int) * 1 * 1160793193133746144211113558395614259357879657481236593977659366999470310988113823300654876737098021696702834768703738566431773338952686145 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogH0)) = N3.frac (91450429673727155366687495003162566307083354472633316159370122572018546719243369026670280692175436296927417211392054151322884169947542552) (1160793193133746144211113558395614259357879657481236593977659366999470310988113823300654876737098021696702834768703738566431773338952686145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2289149335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (20705680256779523067897704779499687726302076983707138383467526794554013907747645939629437872724317104280904208407748934852426002706001299163843626961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (47398394193241918586133308265912631117486520628517573750133299084082248568587850872433119470862141498920643062536098334365804417696818880844534864892224736066891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90126079579 : Int) * (287214102030862647446732296781443441826308054230000441604797461772710746411816120813828669931764263429419090905384225612894288447441 : Int) * (47398394193241918586133308265912631117486520628517573750133299084082248568587850872433119470862141498920643062536098334365804417696818880844534864892224736066891 : Int) = (25885481015844552477802816143233817208525496791301667369279118507904539141659828410382200949941910505708144436680493877159000689128647924907339 : Int) * 2289149335131 * 20705680256779523067897704779499687726302076983707138383467526794554013907747645939629437872724317104280904208407748934852426002706001299163843626961 := rfl
  have hBridge31 : (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogP6) = N3.frac (25885481015844552477802816143233817208525496791301667369279118507904539141659828410382200949941910505708144436680493877159000689128647924907339) (47398394193241918586133308265912631117486520628517573750133299084082248568587850872433119470862141498920643062536098334365804417696818880844534864892224736066891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2289149335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2289149335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5240204678530699350787161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (90126079579 : Int) * (90126079579 : Int) * (5240204678530699350787161 : Int) = (8122710220280240817241 : Int) * 2289149335131 * 2289149335131 := rfl
  have hBridge36 : (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogY) = N3.frac (8122710220280240817241) (5240204678530699350787161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G009082F03LogY ^ 2) = (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogY) := pow_two q11EdgeS003G009082F03LogY
  have hBridge38 : (q11EdgeS003G009082F03LogY ^ 2) = N3.frac (8122710220280240817241) (5240204678530699350787161) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5240204678530699350787161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5240204678530699350787161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5240204678530699350787161 - (8122710220280240817241 : Int) * 1) * (5240204678530699350787161 : Int) = (5232081968310419109969920 : Int) * 1 * 5240204678530699350787161 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G009082F03LogY ^ 2)) = N3.frac (5232081968310419109969920) (5240204678530699350787161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (47398394193241918586133308265912631117486520628517573750133299084082248568587850872433119470862141498920643062536098334365804417696818880844534864892224736066891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5240204678530699350787161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (47324923127786080545102964393905123238116364091518725035323591589837638936461456217183668076524134972078942649611045896350818964924306387147577299609385980395520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5232081968310419109969920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (25885481015844552477802816143233817208525496791301667369279118507904539141659828410382200949941910505708144436680493877159000689128647924907339 : Int) * 5240204678530699350787161 * (47324923127786080545102964393905123238116364091518725035323591589837638936461456217183668076524134972078942649611045896350818964924306387147577299609385980395520 : Int) = (25885481015844552477802816143233817208525496791301667369279118507904539141659828410382200949941910505708144436680493877159000689128647924907339 : Int) * 47398394193241918586133308265912631117486520628517573750133299084082248568587850872433119470862141498920643062536098334365804417696818880844534864892224736066891 * (5232081968310419109969920 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogP6) / ((1 : Rat) - (q11EdgeS003G009082F03LogY ^ 2))) = N3.frac (25885481015844552477802816143233817208525496791301667369279118507904539141659828410382200949941910505708144436680493877159000689128647924907339) (47324923127786080545102964393905123238116364091518725035323591589837638936461456217183668076524134972078942649611045896350818964924306387147577299609385980395520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (47324923127786080545102964393905123238116364091518725035323591589837638936461456217183668076524134972078942649611045896350818964924306387147577299609385980395520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (23662461563893040272551482196952561619058182045759362517661795794918819468230728108591834038262067486039471324805522948175409482462153193573788649804692990197760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (25885481015844552477802816143233817208525496791301667369279118507904539141659828410382200949941910505708144436680493877159000689128647924907339 : Int) * (23662461563893040272551482196952561619058182045759362517661795794918819468230728108591834038262067486039471324805522948175409482462153193573788649804692990197760 : Int) = (25885481015844552477802816143233817208525496791301667369279118507904539141659828410382200949941910505708144436680493877159000689128647924907339 : Int) * 1 * 47324923127786080545102964393905123238116364091518725035323591589837638936461456217183668076524134972078942649611045896350818964924306387147577299609385980395520 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogP6) / ((1 : Rat) - (q11EdgeS003G009082F03LogY ^ 2)))) = N3.frac (25885481015844552477802816143233817208525496791301667369279118507904539141659828410382200949941910505708144436680493877159000689128647924907339) (23662461563893040272551482196952561619058182045759362517661795794918819468230728108591834038262067486039471324805522948175409482462153193573788649804692990197760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G009082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G009082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G009082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G009082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((297409426839 : Int) * 1099511627776 - (1189637707355 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G009082F03LogUp - q11EdgeS003G009082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1189637707355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1189637707355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1189637707355 : Int) = (1 : Int) * 1099511627776 * (1189637707355 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G009082F03LogUp - q11EdgeS003G009082F03LogDown) / q11EdgeS003G009082F03LogDown) = N3.frac (1) (1189637707355) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1160793193133746144211113558395614259357879657481236593977659366999470310988113823300654876737098021696702834768703738566431773338952686145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (23662461563893040272551482196952561619058182045759362517661795794918819468230728108591834038262067486039471324805522948175409482462153193573788649804692990197760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1822009540419764100986464129165347244667480017523470913859958276208749099053766064361571220946179196425039292010025267009506530149585795905181726034961360245227520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((91450429673727155366687495003162566307083354472633316159370122572018546719243369026670280692175436296927417211392054151322884169947542552 : Int) * 23662461563893040272551482196952561619058182045759362517661795794918819468230728108591834038262067486039471324805522948175409482462153193573788649804692990197760 - (25885481015844552477802816143233817208525496791301667369279118507904539141659828410382200949941910505708144436680493877159000689128647924907339 : Int) * 1160793193133746144211113558395614259357879657481236593977659366999470310988113823300654876737098021696702834768703738566431773338952686145) * (1822009540419764100986464129165347244667480017523470913859958276208749099053766064361571220946179196425039292010025267009506530149585795905181726034961360245227520 : Int) = (143542843227044378186317526437262491957626071204360853308589462650675062898700428264488260679905824359754429130214034510021908039304561537765441402848193774145649 : Int) * 1160793193133746144211113558395614259357879657481236593977659366999470310988113823300654876737098021696702834768703738566431773338952686145 * 23662461563893040272551482196952561619058182045759362517661795794918819468230728108591834038262067486039471324805522948175409482462153193573788649804692990197760 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogP6) / ((1 : Rat) - (q11EdgeS003G009082F03LogY ^ 2))))) = N3.frac (143542843227044378186317526437262491957626071204360853308589462650675062898700428264488260679905824359754429130214034510021908039304561537765441402848193774145649) (1822009540419764100986464129165347244667480017523470913859958276208749099053766064361571220946179196425039292010025267009506530149585795905181726034961360245227520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G009082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1822009540419764100986464129165347244667480017523470913859958276208749099053766064361571220946179196425039292010025267009506530149585795905181726034961360245227520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (34752074058909685153703005393320984738683319426030557896804013752150518399310418402892517489360412529469285812569146480741625407211032789329180260371424870400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((143542843227044378186317526437262491957626071204360853308589462650675062898700428264488260679905824359754429130214034510021908039304561537765441402848193774145649 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1822009540419764100986464129165347244667480017523470913859958276208749099053766064361571220946179196425039292010025267009506530149585795905181726034961360245227520) * (34752074058909685153703005393320984738683319426030557896804013752150518399310418402892517489360412529469285812569146480741625407211032789329180260371424870400000000000000000000 : Int) = (123179373220509536206468306749208754204542240425414764414369143440533126134378115224552179825978902866899846469701328188832004563737627145040245709586227435687375752310440700909 : Int) * 1822009540419764100986464129165347244667480017523470913859958276208749099053766064361571220946179196425039292010025267009506530149585795905181726034961360245227520 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogP6) / ((1 : Rat) - (q11EdgeS003G009082F03LogY ^ 2))))) + ((q11EdgeS003G009082F03LogK : Rat) * L2.lo)) = N3.frac (123179373220509536206468306749208754204542240425414764414369143440533126134378115224552179825978902866899846469701328188832004563737627145040245709586227435687375752310440700909) (34752074058909685153703005393320984738683319426030557896804013752150518399310418402892517489360412529469285812569146480741625407211032789329180260371424870400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1160793193133746144211113558395614259357879657481236593977659366999470310988113823300654876737098021696702834768703738566431773338952686145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (23662461563893040272551482196952561619058182045759362517661795794918819468230728108591834038262067486039471324805522948175409482462153193573788649804692990197760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (364401908083952820197292825833069448933496003504694182771991655241749819810753212872314244189235839285007858402005053401901306029917159181036345206992272049045504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((91450429673727155366687495003162566307083354472633316159370122572018546719243369026670280692175436296927417211392054151322884169947542552 : Int) * 23662461563893040272551482196952561619058182045759362517661795794918819468230728108591834038262067486039471324805522948175409482462153193573788649804692990197760 + (25885481015844552477802816143233817208525496791301667369279118507904539141659828410382200949941910505708144436680493877159000689128647924907339 : Int) * 1160793193133746144211113558395614259357879657481236593977659366999470310988113823300654876737098021696702834768703738566431773338952686145) * (364401908083952820197292825833069448933496003504694182771991655241749819810753212872314244189235839285007858402005053401901306029917159181036345206992272049045504 : Int) = (28708568645408876434536320575464714707851951452473740684303193702226367553536935696357457699103879911722675084253650477815230257620123724050309505731994841975171 : Int) * 1160793193133746144211113558395614259357879657481236593977659366999470310988113823300654876737098021696702834768703738566431773338952686145 * 23662461563893040272551482196952561619058182045759362517661795794918819468230728108591834038262067486039471324805522948175409482462153193573788649804692990197760 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogP6) / ((1 : Rat) - (q11EdgeS003G009082F03LogY ^ 2))))) = N3.frac (28708568645408876434536320575464714707851951452473740684303193702226367553536935696357457699103879911722675084253650477815230257620123724050309505731994841975171) (364401908083952820197292825833069448933496003504694182771991655241749819810753212872314244189235839285007858402005053401901306029917159181036345206992272049045504) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (364401908083952820197292825833069448933496003504694182771991655241749819810753212872314244189235839285007858402005053401901306029917159181036345206992272049045504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1189637707355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1822009540419764100986464129165347244667480017523470913859958276208749099053766064361571220946179196425039292010025267009506530149585795905181726034961360245227520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((28708568645408876434536320575464714707851951452473740684303193702226367553536935696357457699103879911722675084253650477815230257620123724050309505731994841975171 : Int) * 1189637707355 + (1 : Int) * 364401908083952820197292825833069448933496003504694182771991655241749819810753212872314244189235839285007858402005053401901306029917159181036345206992272049045504) * (1822009540419764100986464129165347244667480017523470913859958276208749099053766064361571220946179196425039292010025267009506530149585795905181726034961360245227520 : Int) = (143542843228575948908634146040721563668837131820711878104790902651477942866710328136064479658133723415294974558998905708150580507363827597630697304496378120712079 : Int) * 364401908083952820197292825833069448933496003504694182771991655241749819810753212872314244189235839285007858402005053401901306029917159181036345206992272049045504 * 1189637707355 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogP6) / ((1 : Rat) - (q11EdgeS003G009082F03LogY ^ 2))))) + ((q11EdgeS003G009082F03LogUp - q11EdgeS003G009082F03LogDown) / q11EdgeS003G009082F03LogDown)) = N3.frac (143542843228575948908634146040721563668837131820711878104790902651477942866710328136064479658133723415294974558998905708150580507363827597630697304496378120712079) (1822009540419764100986464129165347244667480017523470913859958276208749099053766064361571220946179196425039292010025267009506530149585795905181726034961360245227520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G009082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1822009540419764100986464129165347244667480017523470913859958276208749099053766064361571220946179196425039292010025267009506530149585795905181726034961360245227520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (34752074058909685153703005393320984738683319426030557896804013752150518399310418402892517489360412529469285812569146480741625407211032789329180260371424870400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((143542843228575948908634146040721563668837131820711878104790902651477942866710328136064479658133723415294974558998905708150580507363827597630697304496378120712079 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1822009540419764100986464129165347244667480017523470913859958276208749099053766064361571220946179196425039292010025267009506530149585795905181726034961360245227520) * (34752074058909685153703005393320984738683319426030557896804013752150518399310418402892517489360412529469285812569146480741625407211032789329180260371424870400000000000000000000 : Int) = (123179373220538748599874729694337345593552543565333621245338741067952030143955097555878091623950565948590604250415663958108697315204557389389015632842073713421986093004387669011 : Int) * 1822009540419764100986464129165347244667480017523470913859958276208749099053766064361571220946179196425039292010025267009506530149585795905181726034961360245227520 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogP6) / ((1 : Rat) - (q11EdgeS003G009082F03LogY ^ 2))))) + ((q11EdgeS003G009082F03LogUp - q11EdgeS003G009082F03LogDown) / q11EdgeS003G009082F03LogDown)) + ((q11EdgeS003G009082F03LogK : Rat) * L2.hi)) = N3.frac (123179373220538748599874729694337345593552543565333621245338741067952030143955097555878091623950565948590604250415663958108697315204557389389015632842073713421986093004387669011) (34752074058909685153703005393320984738683319426030557896804013752150518399310418402892517489360412529469285812569146480741625407211032789329180260371424870400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (34752074058909685153703005393320984738683319426030557896804013752150518399310418402892517489360412529469285812569146480741625407211032789329180260371424870400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3897239426013 : Int) * 34752074058909685153703005393320984738683319426030557896804013752150518399310418402892517489360412529469285812569146480741625407211032789329180260371424870400000000000000000000 ≤ (123179373220509536206468306749208754204542240425414764414369143440533126134378115224552179825978902866899846469701328188832004563737627145040245709586227435687375752310440700909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3415025480727553437686468611210225816874272447937225861765802351077432518547961943593942985870374975769689973060081524436345776787375936411343138927953161405247936376952848384 rfl
  have hInt114 : (123179373220509536206468306749208754204542240425414764414369143440533126134378115224552179825978902866899846469701328188832004563737627145040245709586227435687375752310440700909 : Int) * 1099511627776 < ((3897239426013 : Int)+1) * 34752074058909685153703005393320984738683319426030557896804013752150518399310418402892517489360412529469285812569146480741625407211032789329180260371424870400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31337048578182131716016536782110758921809046978093332035038211401073085880762456459298574503490037553699595839509064956305279630423656852917837121443471708994752063623047151615 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogP6) / ((1 : Rat) - (q11EdgeS003G009082F03LogY ^ 2))))) + ((q11EdgeS003G009082F03LogK : Rat) * L2.lo))) = N3.frac (3897239426013) 1099511627776 := root129_rdn_cert (3897239426013 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (34752074058909685153703005393320984738683319426030557896804013752150518399310418402892517489360412529469285812569146480741625407211032789329180260371424870400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3897239426015 : Int)-1) * 34752074058909685153703005393320984738683319426030557896804013752150518399310418402892517489360412529469285812569146480741625407211032789329180260371424870400000000000000000000 < (123179373220538748599874729694337345593552543565333621245338741067952030143955097555878091623950565948590604250415663958108697315204557389389015632842073713421986093004387669011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782317647346850215836910986584484085577111798385843656068505602807850417382180895927555568159512174456985896528552346919405167337786529428301418968529720488812264426922049535 rfl
  have hInt118 : (123179373220538748599874729694337345593552543565333621245338741067952030143955097555878091623950565948590604250415663958108697315204557389389015632842073713421986093004387669011 : Int) * 1099511627776 ≤ (3897239426015 : Int) * 34752074058909685153703005393320984738683319426030557896804013752150518399310418402892517489360412529469285812569146480741625407211032789329180260371424870400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33969756411562834937866094406736500653106207627644714240735508149342667981928237506964961921200900355012299916040594133822220239873246259900878841402895149911187735573077950464 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogP6) / ((1 : Rat) - (q11EdgeS003G009082F03LogY ^ 2))))) + ((q11EdgeS003G009082F03LogUp - q11EdgeS003G009082F03LogDown) / q11EdgeS003G009082F03LogDown)) + ((q11EdgeS003G009082F03LogK : Rat) * L2.hi))) = N3.frac (3897239426015) 1099511627776 := root129_rup_cert (3897239426015 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G009082F03LogPositive.lo = N3.frac (3897239426013) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G009082F03LogPositive.hi = N3.frac (3897239426015) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3897239426013 : Int) * 1099511627776 = (3897239426013 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogP6) / ((1 : Rat) - (q11EdgeS003G009082F03LogY ^ 2))))) + ((q11EdgeS003G009082F03LogK : Rat) * L2.lo))) = q11EdgeS003G009082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3897239426015 : Int) * 1099511627776 = (3897239426015 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G009082F03LogY * q11EdgeS003G009082F03LogP6) / ((1 : Rat) - (q11EdgeS003G009082F03LogY ^ 2))))) + ((q11EdgeS003G009082F03LogUp - q11EdgeS003G009082F03LogDown) / q11EdgeS003G009082F03LogDown)) + ((q11EdgeS003G009082F03LogK : Rat) * L2.hi))) = q11EdgeS003G009082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G009082F03LogValue : QI := ⟨((3897239426013 : Rat) / 1099511627776), ((3897239426015 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G009082F03LogValue_exact : logI q11EdgeS003G009082F03LogArgument = q11EdgeS003G009082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G009082F03LogArgument q11EdgeS003G009082F03LogK q11EdgeS003G009082F03LogPositive q11EdgeS003G009082F03LogValue q11EdgeS003G009082F03LogK_exact q11EdgeS003G009082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082F03LogArgument = N3.frac (884089089515901522422344302592507191465713641) (25534723405234863247855550288765616025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25534723405234863247855550288765616025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25534723405234863247855550288765616024999999 rfl
  have hInt7 : (0 : Int) * 25534723405234863247855550288765616025000000 < (884089089515901522422344302592507191465713641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 884089089515901522422344302592507191465713640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G009082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G009082F03LogPositive.lo = N3.frac (3897239426013) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G009082F03LogPositive.hi = N3.frac (3897239426015) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G009082F03LogValue.lo = N3.frac (3897239426013) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G009082F03LogValue.hi = N3.frac (3897239426015) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3897239426013 : Int) * 1099511627776 = (3897239426013 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G009082F03LogPositive.lo = q11EdgeS003G009082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3897239426015 : Int) * 1099511627776 = (3897239426015 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G009082F03LogPositive.hi = q11EdgeS003G009082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G009082F03AtanMagnitude : Rat := ((29710173949223602584621 : Rat) / 1180954454150000000000)
def q11EdgeS003G009082F03AtanReduced : Rat := ((1180954454150000000000 : Rat) / 29710173949223602584621)
def q11EdgeS003G009082F03AtanRatio : Rat := ((1180954454150000000000 : Rat) / 29710173949223602584621)
def q11EdgeS003G009082F03AtanDown : Rat := ((21852331737 : Rat) / 549755813888)
def q11EdgeS003G009082F03AtanUp : Rat := ((43704663475 : Rat) / 1099511627776)
def q11EdgeS003G009082F03AtanIndex : Nat := 0
theorem q11EdgeS003G009082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G009082F03AtanArgument = q11EdgeS003G009082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G009082F03AtanArgument = N3.frac (29710173949223602584621) (1180954454150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt5 : (0 : Int) * 1180954454150000000000 ≤ (29710173949223602584621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29710173949223602584621 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G009082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G009082F03AtanMagnitude = N3.frac (29710173949223602584621) (1180954454150000000000) := rfl
  have hInt8 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29710173949223602584621 : Int) * 1180954454150000000000 = (29710173949223602584621 : Int) * 1180954454150000000000 := rfl
  have hBridge11 : q11EdgeS003G009082F03AtanArgument = q11EdgeS003G009082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G009082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G009082F03AtanMagnitude = q11EdgeS003G009082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G009082F03AtanMagnitude = N3.frac (29710173949223602584621) (1180954454150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt5 : (1 : Int) * 1180954454150000000000 < (29710173949223602584621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28529219495073602584620 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G009082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29710173949223602584621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29710173949223602584621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1180954454150000000000 * (29710173949223602584621 : Int) = (1180954454150000000000 : Int) * 1 * (29710173949223602584621 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G009082F03AtanMagnitude) = N3.frac (1180954454150000000000) (29710173949223602584621) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G009082F03AtanReduced = N3.frac (1180954454150000000000) (29710173949223602584621) := rfl
  have hInt14 : (29710173949223602584621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29710173949223602584621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1180954454150000000000 : Int) * 29710173949223602584621 = (1180954454150000000000 : Int) * 29710173949223602584621 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G009082F03AtanMagnitude) = q11EdgeS003G009082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G009082F03AtanIndex_exact : atIdx q11EdgeS003G009082F03AtanReduced = q11EdgeS003G009082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G009082F03AtanReduced = N3.frac (1180954454150000000000) (29710173949223602584621) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29710173949223602584621 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29710173949223602584620 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1180954454150000000000 : Int) * 8 < (1 : Int) * 29710173949223602584621 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20262538316023602584620 rfl
  have hBridge13 : q11EdgeS003G009082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G009082F03AtanIndex]
theorem q11EdgeS003G009082F03AtanRatio_exact : (q11EdgeS003G009082F03AtanReduced - (q11EdgeS003G009082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G009082F03AtanReduced * ((q11EdgeS003G009082F03AtanIndex : Rat) / 4)) = q11EdgeS003G009082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G009082F03AtanReduced = N3.frac (1180954454150000000000) (29710173949223602584621) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G009082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G009082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G009082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G009082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29710173949223602584621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29710173949223602584621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1180954454150000000000 : Int) * 1 - (0 : Int) * 29710173949223602584621) * (29710173949223602584621 : Int) = (1180954454150000000000 : Int) * 29710173949223602584621 * 1 := rfl
  have hBridge16 : (q11EdgeS003G009082F03AtanReduced - ((q11EdgeS003G009082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1180954454150000000000) (29710173949223602584621) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29710173949223602584621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1180954454150000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29710173949223602584621 * 1 := rfl
  have hBridge22 : (q11EdgeS003G009082F03AtanReduced * ((q11EdgeS003G009082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G009082F03AtanReduced * ((q11EdgeS003G009082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29710173949223602584621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29710173949223602584621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1180954454150000000000 : Int) * 1 * (29710173949223602584621 : Int) = (1180954454150000000000 : Int) * 29710173949223602584621 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G009082F03AtanReduced - ((q11EdgeS003G009082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G009082F03AtanReduced * ((q11EdgeS003G009082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1180954454150000000000) (29710173949223602584621) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G009082F03AtanRatio = N3.frac (1180954454150000000000) (29710173949223602584621) := rfl
  have hInt35 : (29710173949223602584621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29710173949223602584621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1180954454150000000000 : Int) * 29710173949223602584621 = (1180954454150000000000 : Int) * 29710173949223602584621 := rfl
  have hBridge38 : ((q11EdgeS003G009082F03AtanReduced - ((q11EdgeS003G009082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G009082F03AtanReduced * ((q11EdgeS003G009082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G009082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G009082F03AtanDown_exact : rdn q11EdgeS003G009082F03AtanRatio = q11EdgeS003G009082F03AtanDown := by
  have hBridge1 : q11EdgeS003G009082F03AtanRatio = N3.frac (1180954454150000000000) (29710173949223602584621) := rfl
  have hInt2 : 0 < (29710173949223602584621 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (43704663474 : Int) * 29710173949223602584621 ≤ (1180954454150000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6964943931622587166646 rfl
  have hInt4 : (1180954454150000000000 : Int) * 1099511627776 < ((43704663474 : Int)+1) * 29710173949223602584621 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22745230017601015417974 rfl
  have hBridge5 : (rdn q11EdgeS003G009082F03AtanRatio) = N3.frac (43704663474) 1099511627776 := root129_rdn_cert (43704663474 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G009082F03AtanDown = N3.frac (21852331737) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43704663474 : Int) * 549755813888 = (21852331737 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G009082F03AtanRatio) = q11EdgeS003G009082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G009082F03AtanUp_exact : rup q11EdgeS003G009082F03AtanRatio = q11EdgeS003G009082F03AtanUp := by
  have hBridge1 : q11EdgeS003G009082F03AtanRatio = N3.frac (1180954454150000000000) (29710173949223602584621) := rfl
  have hInt2 : 0 < (29710173949223602584621 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((43704663475 : Int)-1) * 29710173949223602584621 < (1180954454150000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6964943931622587166645 rfl
  have hInt4 : (1180954454150000000000 : Int) * 1099511627776 ≤ (43704663475 : Int) * 29710173949223602584621 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22745230017601015417975 rfl
  have hBridge5 : (rup q11EdgeS003G009082F03AtanRatio) = N3.frac (43704663475) 1099511627776 := root129_rup_cert (43704663475 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G009082F03AtanUp = N3.frac (43704663475) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43704663475 : Int) * 1099511627776 = (43704663475 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G009082F03AtanRatio) = q11EdgeS003G009082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G009082F03AtanH0 : Rat := ((970354595790786027700853095056469585501942178401405205161701719635579295279345160971057260740130698681781118376678678733 : Rat) / (385 * 2 ^ 390))
def q11EdgeS003G009082F03AtanH1 : Rat := ((3209282410698995593771612832943131760028751202531481013878294641351417812154669503708946460372009 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS003G009082F03AtanH2 : Rat := ((2123341778629461147803755855596896154635567885222060463534202409796016493 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G009082F03AtanH3 : Rat := ((1003549209326860209479528250813881337625775218215 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G009082F03AtanH4 : Rat := ((3320248284319135153507463 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G009082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G009082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G009082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G009082F03AtanP1 : Rat := ((477524402343897437169 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G009082F03AtanP2 : Rat := ((228029554833896440185184043167406302734561 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G009082F03AtanP3 : Rat := ((108889676888801386435523720743494976814216699000875284382297809 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G009082F03AtanP4 : Rat := ((51997477877744983370613662496283041817207860043241166681840793815501485746423862721 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G009082F03AtanP5 : Rat := ((24830064546960201673960506438667948605791645746221871893761824068035245915600084657082567238537378876849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G009082F03AtanP6 : Rat := ((11856961732947566784597850213856463720926620179274796777905664877236262056257855860560271975497486280574876457057126766200481 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G009082F03AtanH6_exact : hsum (-q11EdgeS003G009082F03AtanDown ^ 2) 6 0 = q11EdgeS003G009082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G009082F03AtanDown = N3.frac (21852331737) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21852331737 : Int) * (21852331737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (477524402343897437169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanDown) = N3.frac (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F03AtanDown ^ 2) = (q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanDown) := pow_two q11EdgeS003G009082F03AtanDown
  have hBridge8 : (q11EdgeS003G009082F03AtanDown ^ 2) = N3.frac (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082F03AtanDown ^ 2)) = N3.frac (-477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G009082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G009082F03AtanH5_exact : hsum (-q11EdgeS003G009082F03AtanDown ^ 2) 5 1 = q11EdgeS003G009082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G009082F03AtanDown = N3.frac (21852331737) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21852331737 : Int) * (21852331737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (477524402343897437169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanDown) = N3.frac (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F03AtanDown ^ 2) = (q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanDown) := pow_two q11EdgeS003G009082F03AtanDown
  have hBridge8 : (q11EdgeS003G009082F03AtanDown ^ 2) = N3.frac (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082F03AtanDown ^ 2)) = N3.frac (-477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-477524402343897437169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G009082F03AtanDown ^ 2)) * q11EdgeS003G009082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G009082F03AtanDown ^ 2)) * q11EdgeS003G009082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G009082F03AtanDown ^ 2)) * q11EdgeS003G009082F03AtanH6)) = q11EdgeS003G009082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082F03AtanDown ^ 2) 5 0 q11EdgeS003G009082F03AtanH6 q11EdgeS003G009082F03AtanH5 q11EdgeS003G009082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b475b1366ca75d0a : q11EdgeS003G009082F03AtanH4 = N3.frac (3320248284319135153507463) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G009082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F03AtanH4_exact : hsum (-q11EdgeS003G009082F03AtanDown ^ 2) 4 2 = q11EdgeS003G009082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G009082F03AtanDown = N3.frac (21852331737) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21852331737 : Int) * (21852331737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (477524402343897437169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanDown) = N3.frac (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F03AtanDown ^ 2) = (q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanDown) := pow_two q11EdgeS003G009082F03AtanDown
  have hBridge8 : (q11EdgeS003G009082F03AtanDown ^ 2) = N3.frac (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082F03AtanDown ^ 2)) = N3.frac (-477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082F03AtanH4 = N3.frac (3320248284319135153507463) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b475b1366ca75d0a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-477524402343897437169 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-477524402343897437169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G009082F03AtanDown ^ 2)) * q11EdgeS003G009082F03AtanH5) = N3.frac (-477524402343897437169) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-477524402343897437169 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3320248284319135153507463 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G009082F03AtanDown ^ 2)) * q11EdgeS003G009082F03AtanH5)) = N3.frac (3320248284319135153507463) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3320248284319135153507463 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3320248284319135153507463 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G009082F03AtanDown ^ 2)) * q11EdgeS003G009082F03AtanH5)) = q11EdgeS003G009082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082F03AtanDown ^ 2) 4 1 q11EdgeS003G009082F03AtanH5 q11EdgeS003G009082F03AtanH4 q11EdgeS003G009082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e158141491385a50 : q11EdgeS003G009082F03AtanH3 = N3.frac (1003549209326860209479528250813881337625775218215) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G009082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F03AtanH3_exact : hsum (-q11EdgeS003G009082F03AtanDown ^ 2) 3 3 = q11EdgeS003G009082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G009082F03AtanDown = N3.frac (21852331737) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21852331737 : Int) * (21852331737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (477524402343897437169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanDown) = N3.frac (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F03AtanDown ^ 2) = (q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanDown) := pow_two q11EdgeS003G009082F03AtanDown
  have hBridge8 : (q11EdgeS003G009082F03AtanDown ^ 2) = N3.frac (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082F03AtanDown ^ 2)) = N3.frac (-477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082F03AtanH3 = N3.frac (1003549209326860209479528250813881337625775218215) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e158141491385a50
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082F03AtanH4 = N3.frac (3320248284319135153507463) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b475b1366ca75d0a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-477524402343897437169 : Int) * (3320248284319135153507463 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-176166619733649540786438811223319769668343583 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082F03AtanDown ^ 2)) * q11EdgeS003G009082F03AtanH4) = N3.frac (-176166619733649540786438811223319769668343583) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-176166619733649540786438811223319769668343583 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003549209326860209479528250813881337625775218215 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G009082F03AtanDown ^ 2)) * q11EdgeS003G009082F03AtanH4)) = N3.frac (1003549209326860209479528250813881337625775218215) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003549209326860209479528250813881337625775218215 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003549209326860209479528250813881337625775218215 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G009082F03AtanDown ^ 2)) * q11EdgeS003G009082F03AtanH4)) = q11EdgeS003G009082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082F03AtanDown ^ 2) 3 2 q11EdgeS003G009082F03AtanH4 q11EdgeS003G009082F03AtanH3 q11EdgeS003G009082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d9803b3f6f14f556 : q11EdgeS003G009082F03AtanH2 = N3.frac (2123341778629461147803755855596896154635567885222060463534202409796016493) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G009082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F03AtanH2_exact : hsum (-q11EdgeS003G009082F03AtanDown ^ 2) 2 4 = q11EdgeS003G009082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G009082F03AtanDown = N3.frac (21852331737) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21852331737 : Int) * (21852331737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (477524402343897437169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanDown) = N3.frac (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F03AtanDown ^ 2) = (q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanDown) := pow_two q11EdgeS003G009082F03AtanDown
  have hBridge8 : (q11EdgeS003G009082F03AtanDown ^ 2) = N3.frac (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082F03AtanDown ^ 2)) = N3.frac (-477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082F03AtanH2 = N3.frac (2123341778629461147803755855596896154635567885222060463534202409796016493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d9803b3f6f14f556
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082F03AtanH3 = N3.frac (1003549209326860209479528250813881337625775218215) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e158141491385a50
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-477524402343897437169 : Int) * (1003549209326860209479528250813881337625775218215 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-479219236406499745229789996885536943874735641283719091171010226833335 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082F03AtanDown ^ 2)) * q11EdgeS003G009082F03AtanH3) = N3.frac (-479219236406499745229789996885536943874735641283719091171010226833335) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-479219236406499745229789996885536943874735641283719091171010226833335 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2123341778629461147803755855596896154635567885222060463534202409796016493 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G009082F03AtanDown ^ 2)) * q11EdgeS003G009082F03AtanH3)) = N3.frac (2123341778629461147803755855596896154635567885222060463534202409796016493) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2123341778629461147803755855596896154635567885222060463534202409796016493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2123341778629461147803755855596896154635567885222060463534202409796016493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G009082F03AtanDown ^ 2)) * q11EdgeS003G009082F03AtanH3)) = q11EdgeS003G009082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082F03AtanDown ^ 2) 2 3 q11EdgeS003G009082F03AtanH3 q11EdgeS003G009082F03AtanH2 q11EdgeS003G009082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_caf21301cc75fd57 : q11EdgeS003G009082F03AtanH1 = N3.frac (3209282410698995593771612832943131760028751202531481013878294641351417812154669503708946460372009) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G009082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F03AtanH1_exact : hsum (-q11EdgeS003G009082F03AtanDown ^ 2) 1 5 = q11EdgeS003G009082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G009082F03AtanDown = N3.frac (21852331737) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21852331737 : Int) * (21852331737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (477524402343897437169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanDown) = N3.frac (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F03AtanDown ^ 2) = (q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanDown) := pow_two q11EdgeS003G009082F03AtanDown
  have hBridge8 : (q11EdgeS003G009082F03AtanDown ^ 2) = N3.frac (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082F03AtanDown ^ 2)) = N3.frac (-477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082F03AtanH1 = N3.frac (3209282410698995593771612832943131760028751202531481013878294641351417812154669503708946460372009) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_caf21301cc75fd57
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082F03AtanH2 = N3.frac (2123341778629461147803755855596896154635567885222060463534202409796016493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d9803b3f6f14f556
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-477524402343897437169 : Int) * (2123341778629461147803755855596896154635567885222060463534202409796016493 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-1013947513811861610091759950307074940990798514651271974957800554155774106707316158007955228317 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082F03AtanDown ^ 2)) * q11EdgeS003G009082F03AtanH2) = N3.frac (-1013947513811861610091759950307074940990798514651271974957800554155774106707316158007955228317) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-1013947513811861610091759950307074940990798514651271974957800554155774106707316158007955228317 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3209282410698995593771612832943131760028751202531481013878294641351417812154669503708946460372009 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G009082F03AtanDown ^ 2)) * q11EdgeS003G009082F03AtanH2)) = N3.frac (3209282410698995593771612832943131760028751202531481013878294641351417812154669503708946460372009) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3209282410698995593771612832943131760028751202531481013878294641351417812154669503708946460372009 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3209282410698995593771612832943131760028751202531481013878294641351417812154669503708946460372009 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G009082F03AtanDown ^ 2)) * q11EdgeS003G009082F03AtanH2)) = q11EdgeS003G009082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082F03AtanDown ^ 2) 1 4 q11EdgeS003G009082F03AtanH2 q11EdgeS003G009082F03AtanH1 q11EdgeS003G009082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c329e660ff8a3148 : q11EdgeS003G009082F03AtanH0 = N3.frac (970354595790786027700853095056469585501942178401405205161701719635579295279345160971057260740130698681781118376678678733) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G009082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F03AtanH0_exact : hsum (-q11EdgeS003G009082F03AtanDown ^ 2) 0 6 = q11EdgeS003G009082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G009082F03AtanDown = N3.frac (21852331737) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21852331737 : Int) * (21852331737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (477524402343897437169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanDown) = N3.frac (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F03AtanDown ^ 2) = (q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanDown) := pow_two q11EdgeS003G009082F03AtanDown
  have hBridge8 : (q11EdgeS003G009082F03AtanDown ^ 2) = N3.frac (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082F03AtanDown ^ 2)) = N3.frac (-477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082F03AtanH0 = N3.frac (970354595790786027700853095056469585501942178401405205161701719635579295279345160971057260740130698681781118376678678733) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c329e660ff8a3148
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082F03AtanH1 = N3.frac (3209282410698995593771612832943131760028751202531481013878294641351417812154669503708946460372009) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_caf21301cc75fd57
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-477524402343897437169 : Int) * (3209282410698995593771612832943131760028751202531481013878294641351417812154669503708946460372009 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-510836888373940089702453011069058655222597222863400736544229845035289170346108494190259780233622707694195304481267507 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082F03AtanDown ^ 2)) * q11EdgeS003G009082F03AtanH1) = N3.frac (-510836888373940089702453011069058655222597222863400736544229845035289170346108494190259780233622707694195304481267507) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-510836888373940089702453011069058655222597222863400736544229845035289170346108494190259780233622707694195304481267507 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970354595790786027700853095056469585501942178401405205161701719635579295279345160971057260740130698681781118376678678733 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G009082F03AtanDown ^ 2)) * q11EdgeS003G009082F03AtanH1)) = N3.frac (970354595790786027700853095056469585501942178401405205161701719635579295279345160971057260740130698681781118376678678733) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970354595790786027700853095056469585501942178401405205161701719635579295279345160971057260740130698681781118376678678733 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970354595790786027700853095056469585501942178401405205161701719635579295279345160971057260740130698681781118376678678733 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G009082F03AtanDown ^ 2)) * q11EdgeS003G009082F03AtanH1)) = q11EdgeS003G009082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082F03AtanDown ^ 2) 0 5 q11EdgeS003G009082F03AtanH1 q11EdgeS003G009082F03AtanH0 q11EdgeS003G009082F03AtanH1_exact hBridge33
theorem q11EdgeS003G009082F03AtanP0_exact : (q11EdgeS003G009082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G009082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G009082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G009082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a09c104d9ad82cf0 : q11EdgeS003G009082F03AtanP1 = N3.frac (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G009082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F03AtanP1_exact : (q11EdgeS003G009082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G009082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G009082F03AtanP1 = N3.frac (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a09c104d9ad82cf0
  have hBridge2 : q11EdgeS003G009082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G009082F03AtanDown = N3.frac (21852331737) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21852331737 : Int) * (21852331737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (477524402343897437169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanDown) = N3.frac (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F03AtanDown ^ 2) = (q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanDown) := pow_two q11EdgeS003G009082F03AtanDown
  have hBridge10 : (q11EdgeS003G009082F03AtanDown ^ 2) = N3.frac (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (477524402343897437169 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (477524402343897437169 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F03AtanP0 * (q11EdgeS003G009082F03AtanDown ^ 2)) = N3.frac (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (477524402343897437169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (477524402343897437169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082F03AtanP0 * (q11EdgeS003G009082F03AtanDown ^ 2)) = q11EdgeS003G009082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F03AtanDown ^ 2) 0 q11EdgeS003G009082F03AtanP0 q11EdgeS003G009082F03AtanP1 q11EdgeS003G009082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_58c12c120a76096c : q11EdgeS003G009082F03AtanP2 = N3.frac (228029554833896440185184043167406302734561) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G009082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F03AtanP2_exact : (q11EdgeS003G009082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G009082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G009082F03AtanP2 = N3.frac (228029554833896440185184043167406302734561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_58c12c120a76096c
  have hBridge2 : q11EdgeS003G009082F03AtanP1 = N3.frac (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a09c104d9ad82cf0
  have hBridge3 : q11EdgeS003G009082F03AtanDown = N3.frac (21852331737) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21852331737 : Int) * (21852331737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (477524402343897437169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanDown) = N3.frac (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F03AtanDown ^ 2) = (q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanDown) := pow_two q11EdgeS003G009082F03AtanDown
  have hBridge10 : (q11EdgeS003G009082F03AtanDown ^ 2) = N3.frac (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (477524402343897437169 : Int) * (477524402343897437169 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (228029554833896440185184043167406302734561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F03AtanP1 * (q11EdgeS003G009082F03AtanDown ^ 2)) = N3.frac (228029554833896440185184043167406302734561) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (228029554833896440185184043167406302734561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (228029554833896440185184043167406302734561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082F03AtanP1 * (q11EdgeS003G009082F03AtanDown ^ 2)) = q11EdgeS003G009082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F03AtanDown ^ 2) 1 q11EdgeS003G009082F03AtanP1 q11EdgeS003G009082F03AtanP2 q11EdgeS003G009082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5ad2dfa56123e2b5 : q11EdgeS003G009082F03AtanP3 = N3.frac (108889676888801386435523720743494976814216699000875284382297809) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G009082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F03AtanP3_exact : (q11EdgeS003G009082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G009082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G009082F03AtanP3 = N3.frac (108889676888801386435523720743494976814216699000875284382297809) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5ad2dfa56123e2b5
  have hBridge2 : q11EdgeS003G009082F03AtanP2 = N3.frac (228029554833896440185184043167406302734561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_58c12c120a76096c
  have hBridge3 : q11EdgeS003G009082F03AtanDown = N3.frac (21852331737) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21852331737 : Int) * (21852331737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (477524402343897437169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanDown) = N3.frac (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F03AtanDown ^ 2) = (q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanDown) := pow_two q11EdgeS003G009082F03AtanDown
  have hBridge10 : (q11EdgeS003G009082F03AtanDown ^ 2) = N3.frac (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (228029554833896440185184043167406302734561 : Int) * (477524402343897437169 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (108889676888801386435523720743494976814216699000875284382297809 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F03AtanP2 * (q11EdgeS003G009082F03AtanDown ^ 2)) = N3.frac (108889676888801386435523720743494976814216699000875284382297809) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108889676888801386435523720743494976814216699000875284382297809 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (108889676888801386435523720743494976814216699000875284382297809 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082F03AtanP2 * (q11EdgeS003G009082F03AtanDown ^ 2)) = q11EdgeS003G009082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F03AtanDown ^ 2) 2 q11EdgeS003G009082F03AtanP2 q11EdgeS003G009082F03AtanP3 q11EdgeS003G009082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_189a3ecd48a95815 : q11EdgeS003G009082F03AtanP4 = N3.frac (51997477877744983370613662496283041817207860043241166681840793815501485746423862721) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G009082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F03AtanP4_exact : (q11EdgeS003G009082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G009082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G009082F03AtanP4 = N3.frac (51997477877744983370613662496283041817207860043241166681840793815501485746423862721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_189a3ecd48a95815
  have hBridge2 : q11EdgeS003G009082F03AtanP3 = N3.frac (108889676888801386435523720743494976814216699000875284382297809) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5ad2dfa56123e2b5
  have hBridge3 : q11EdgeS003G009082F03AtanDown = N3.frac (21852331737) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21852331737 : Int) * (21852331737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (477524402343897437169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanDown) = N3.frac (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F03AtanDown ^ 2) = (q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanDown) := pow_two q11EdgeS003G009082F03AtanDown
  have hBridge10 : (q11EdgeS003G009082F03AtanDown ^ 2) = N3.frac (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (108889676888801386435523720743494976814216699000875284382297809 : Int) * (477524402343897437169 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (51997477877744983370613662496283041817207860043241166681840793815501485746423862721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F03AtanP3 * (q11EdgeS003G009082F03AtanDown ^ 2)) = N3.frac (51997477877744983370613662496283041817207860043241166681840793815501485746423862721) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51997477877744983370613662496283041817207860043241166681840793815501485746423862721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (51997477877744983370613662496283041817207860043241166681840793815501485746423862721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082F03AtanP3 * (q11EdgeS003G009082F03AtanDown ^ 2)) = q11EdgeS003G009082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F03AtanDown ^ 2) 3 q11EdgeS003G009082F03AtanP3 q11EdgeS003G009082F03AtanP4 q11EdgeS003G009082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7a1078d00b6ebd5b : q11EdgeS003G009082F03AtanP5 = N3.frac (24830064546960201673960506438667948605791645746221871893761824068035245915600084657082567238537378876849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G009082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F03AtanP5_exact : (q11EdgeS003G009082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G009082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G009082F03AtanP5 = N3.frac (24830064546960201673960506438667948605791645746221871893761824068035245915600084657082567238537378876849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7a1078d00b6ebd5b
  have hBridge2 : q11EdgeS003G009082F03AtanP4 = N3.frac (51997477877744983370613662496283041817207860043241166681840793815501485746423862721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_189a3ecd48a95815
  have hBridge3 : q11EdgeS003G009082F03AtanDown = N3.frac (21852331737) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21852331737 : Int) * (21852331737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (477524402343897437169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanDown) = N3.frac (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F03AtanDown ^ 2) = (q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanDown) := pow_two q11EdgeS003G009082F03AtanDown
  have hBridge10 : (q11EdgeS003G009082F03AtanDown ^ 2) = N3.frac (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51997477877744983370613662496283041817207860043241166681840793815501485746423862721 : Int) * (477524402343897437169 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (24830064546960201673960506438667948605791645746221871893761824068035245915600084657082567238537378876849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F03AtanP4 * (q11EdgeS003G009082F03AtanDown ^ 2)) = N3.frac (24830064546960201673960506438667948605791645746221871893761824068035245915600084657082567238537378876849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24830064546960201673960506438667948605791645746221871893761824068035245915600084657082567238537378876849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (24830064546960201673960506438667948605791645746221871893761824068035245915600084657082567238537378876849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082F03AtanP4 * (q11EdgeS003G009082F03AtanDown ^ 2)) = q11EdgeS003G009082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F03AtanDown ^ 2) 4 q11EdgeS003G009082F03AtanP4 q11EdgeS003G009082F03AtanP5 q11EdgeS003G009082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_65cf104e003365db : q11EdgeS003G009082F03AtanP6 = N3.frac (11856961732947566784597850213856463720926620179274796777905664877236262056257855860560271975497486280574876457057126766200481) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G009082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F03AtanP6_exact : (q11EdgeS003G009082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G009082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G009082F03AtanP6 = N3.frac (11856961732947566784597850213856463720926620179274796777905664877236262056257855860560271975497486280574876457057126766200481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_65cf104e003365db
  have hBridge2 : q11EdgeS003G009082F03AtanP5 = N3.frac (24830064546960201673960506438667948605791645746221871893761824068035245915600084657082567238537378876849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7a1078d00b6ebd5b
  have hBridge3 : q11EdgeS003G009082F03AtanDown = N3.frac (21852331737) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21852331737 : Int) * (21852331737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (477524402343897437169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanDown) = N3.frac (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F03AtanDown ^ 2) = (q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanDown) := pow_two q11EdgeS003G009082F03AtanDown
  have hBridge10 : (q11EdgeS003G009082F03AtanDown ^ 2) = N3.frac (477524402343897437169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24830064546960201673960506438667948605791645746221871893761824068035245915600084657082567238537378876849 : Int) * (477524402343897437169 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (11856961732947566784597850213856463720926620179274796777905664877236262056257855860560271975497486280574876457057126766200481 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F03AtanP5 * (q11EdgeS003G009082F03AtanDown ^ 2)) = N3.frac (11856961732947566784597850213856463720926620179274796777905664877236262056257855860560271975497486280574876457057126766200481) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11856961732947566784597850213856463720926620179274796777905664877236262056257855860560271975497486280574876457057126766200481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (11856961732947566784597850213856463720926620179274796777905664877236262056257855860560271975497486280574876457057126766200481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082F03AtanP5 * (q11EdgeS003G009082F03AtanDown ^ 2)) = q11EdgeS003G009082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F03AtanDown ^ 2) 5 q11EdgeS003G009082F03AtanP5 q11EdgeS003G009082F03AtanP6 q11EdgeS003G009082F03AtanP5_exact hBridge19
def q11EdgeS003G009082F03AtanSeries : QI := ⟨((83312710883013135150530916932962298225765695916306809662070427726576068595138441303931880754875986610465141981680219551097302779357013886840362648341122567 : Rat) / (5005 * 2 ^ 507)), ((83312710884920404819562551245440246045194453111324791565412448703194001453567318215884755790845886858231575407811990936842386462949328936287482960713019897 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G009082F03AtanShifted : QI := ⟨((83312710883013135150530916932962298225765695916306809662070427726576068595138441303931880754875986610465141981680219551097302779357013886840362648341122567 : Rat) / (5005 * 2 ^ 507)), ((83312710884920404819562551245440246045194453111324791565412448703194001453567318215884755790845886858231575407811990936842386462949328936287482960713019897 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G009082F03AtanPositive : QI := ⟨((61240181423749187102825031031415192944130206476489051967213205421897472687348921566848866803780116670775651208256496943184559965392034576616298848228899530687672715202219 : Rat) / (95462799072265625 * 2 ^ 507)), ((61240181423785565384981345101309809442265868678025157075621606315652490501834504983258138250248724645437831616464773836455640057062828404987420159960994818411756080443733 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS003G009082F03AtanValue : QI := ⟨((841713579317 : Rat) / 549755813888), ((420856789659 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_625576968edb26f8 : q11EdgeS003G009082F03AtanSeries.lo = N3.frac (83312710883013135150530916932962298225765695916306809662070427726576068595138441303931880754875986610465141981680219551097302779357013886840362648341122567) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G009082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_751d0d166d5ed416 : q11EdgeS003G009082F03AtanSeries.hi = N3.frac (83312710884920404819562551245440246045194453111324791565412448703194001453567318215884755790845886858231575407811990936842386462949328936287482960713019897) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G009082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F03AtanSeries_exact : atser q11EdgeS003G009082F03AtanRatio = q11EdgeS003G009082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G009082F03AtanRatio q11EdgeS003G009082F03AtanDown q11EdgeS003G009082F03AtanUp q11EdgeS003G009082F03AtanH0 q11EdgeS003G009082F03AtanP6 q11EdgeS003G009082F03AtanSeries
    q11EdgeS003G009082F03AtanDown_exact q11EdgeS003G009082F03AtanUp_exact q11EdgeS003G009082F03AtanH0_exact q11EdgeS003G009082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082F03AtanDown = N3.frac (21852331737) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G009082F03AtanUp = N3.frac (43704663475) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G009082F03AtanH0 = N3.frac (970354595790786027700853095056469585501942178401405205161701719635579295279345160971057260740130698681781118376678678733) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c329e660ff8a3148
  have hBridge7 : q11EdgeS003G009082F03AtanP6 = N3.frac (11856961732947566784597850213856463720926620179274796777905664877236262056257855860560271975497486280574876457057126766200481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_65cf104e003365db
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (21852331737 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21852331737 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G009082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (21852331737 : Int) * (970354595790786027700853095056469585501942178401405205161701719635579295279345160971057260740130698681781118376678678733 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (21204510529742800125303513231077168130439326140219942890152050704920045508612928541665208317315842176331869596790049411928362849221 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanH0) = N3.frac (21204510529742800125303513231077168130439326140219942890152050704920045508612928541665208317315842176331869596790049411928362849221) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21852331737 : Int) * (11856961732947566784597850213856463720926620179274796777905664877236262056257855860560271975497486280574876457057126766200481 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (259102261181284632203994645010227839331393893191711271274053300988916178179212423077292677891515405812728459407403568855074949860965497 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanP6) = N3.frac (259102261181284632203994645010227839331393893191711271274053300988916178179212423077292677891515405812728459407403568855074949860965497) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (259102261181284632203994645010227839331393893191711271274053300988916178179212423077292677891515405812728459407403568855074949860965497 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (259102261181284632203994645010227839331393893191711271274053300988916178179212423077292677891515405812728459407403568855074949860965497 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanP6) / (13 : Rat)) = N3.frac (259102261181284632203994645010227839331393893191711271274053300988916178179212423077292677891515405812728459407403568855074949860965497) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((21204510529742800125303513231077168130439326140219942890152050704920045508612928541665208317315842176331869596790049411928362849221 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (259102261181284632203994645010227839331393893191711271274053300988916178179212423077292677891515405812728459407403568855074949860965497 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (83312710883013135150530916932962298225765695916306809662070427726576068595138441303931880754875986610465141981680219551097302779357013886840362648341122567 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanH0) - ((q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanP6) / (13 : Rat))) = N3.frac (83312710883013135150530916932962298225765695916306809662070427726576068595138441303931880754875986610465141981680219551097302779357013886840362648341122567) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((21204510529742800125303513231077168130439326140219942890152050704920045508612928541665208317315842176331869596790049411928362849221 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (259102261181284632203994645010227839331393893191711271274053300988916178179212423077292677891515405812728459407403568855074949860965497 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (83312710883013135350039658042551465022841572574182245947243725484193747476159483065397337952869552379980503958147082026898216523057761905248074041284555257 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanH0) + ((q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanP6) / (13 : Rat))) = N3.frac (83312710883013135350039658042551465022841572574182245947243725484193747476159483065397337952869552379980503958147082026898216523057761905248074041284555257) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((43704663475 : Int) * 549755813888 - (21852331737 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G009082F03AtanUp - q11EdgeS003G009082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((83312710883013135350039658042551465022841572574182245947243725484193747476159483065397337952869552379980503958147082026898216523057761905248074041284555257 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (83312710884920404819562551245440246045194453111324791565412448703194001453567318215884755790845886858231575407811990936842386462949328936287482960713019897 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanH0) + ((q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G009082F03AtanUp - q11EdgeS003G009082F03AtanDown)) = N3.frac (83312710884920404819562551245440246045194453111324791565412448703194001453567318215884755790845886858231575407811990936842386462949328936287482960713019897) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G009082F03AtanSeries.lo = N3.frac (83312710883013135150530916932962298225765695916306809662070427726576068595138441303931880754875986610465141981680219551097302779357013886840362648341122567) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_625576968edb26f8
  have hBridge52 : q11EdgeS003G009082F03AtanSeries.hi = N3.frac (83312710884920404819562551245440246045194453111324791565412448703194001453567318215884755790845886858231575407811990936842386462949328936287482960713019897) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_751d0d166d5ed416
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (83312710883013135150530916932962298225765695916306809662070427726576068595138441303931880754875986610465141981680219551097302779357013886840362648341122567 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (83312710883013135150530916932962298225765695916306809662070427726576068595138441303931880754875986610465141981680219551097302779357013886840362648341122567 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanH0) - ((q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanP6) / (13 : Rat))) = q11EdgeS003G009082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (83312710884920404819562551245440246045194453111324791565412448703194001453567318215884755790845886858231575407811990936842386462949328936287482960713019897 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (83312710884920404819562551245440246045194453111324791565412448703194001453567318215884755790845886858231575407811990936842386462949328936287482960713019897 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanH0) + ((q11EdgeS003G009082F03AtanDown * q11EdgeS003G009082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G009082F03AtanUp - q11EdgeS003G009082F03AtanDown)) = q11EdgeS003G009082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_652c6630ee6d0da5 : q11EdgeS003G009082F03AtanShifted.lo = N3.frac (83312710883013135150530916932962298225765695916306809662070427726576068595138441303931880754875986610465141981680219551097302779357013886840362648341122567) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G009082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_682159040692c564 : q11EdgeS003G009082F03AtanShifted.hi = N3.frac (83312710884920404819562551245440246045194453111324791565412448703194001453567318215884755790845886858231575407811990936842386462949328936287482960713019897) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G009082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F03AtanShifted_exact : atanS q11EdgeS003G009082F03AtanReduced = q11EdgeS003G009082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G009082F03AtanReduced q11EdgeS003G009082F03AtanRatio q11EdgeS003G009082F03AtanIndex q11EdgeS003G009082F03AtanSeries q11EdgeS003G009082F03AtanShifted
    q11EdgeS003G009082F03AtanIndex_exact q11EdgeS003G009082F03AtanRatio_exact q11EdgeS003G009082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082F03AtanSeries.lo = N3.frac (83312710883013135150530916932962298225765695916306809662070427726576068595138441303931880754875986610465141981680219551097302779357013886840362648341122567) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_625576968edb26f8
  have hBridge5 : q11EdgeS003G009082F03AtanSeries.hi = N3.frac (83312710884920404819562551245440246045194453111324791565412448703194001453567318215884755790845886858231575407811990936842386462949328936287482960713019897) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_751d0d166d5ed416
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (83312710883013135150530916932962298225765695916306809662070427726576068595138441303931880754875986610465141981680219551097302779357013886840362648341122567 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (83312710883013135150530916932962298225765695916306809662070427726576068595138441303931880754875986610465141981680219551097302779357013886840362648341122567 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G009082F03AtanSeries.lo) = N3.frac (83312710883013135150530916932962298225765695916306809662070427726576068595138441303931880754875986610465141981680219551097302779357013886840362648341122567) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (83312710884920404819562551245440246045194453111324791565412448703194001453567318215884755790845886858231575407811990936842386462949328936287482960713019897 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (83312710884920404819562551245440246045194453111324791565412448703194001453567318215884755790845886858231575407811990936842386462949328936287482960713019897 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G009082F03AtanSeries.hi) = N3.frac (83312710884920404819562551245440246045194453111324791565412448703194001453567318215884755790845886858231575407811990936842386462949328936287482960713019897) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G009082F03AtanShifted.lo = N3.frac (83312710883013135150530916932962298225765695916306809662070427726576068595138441303931880754875986610465141981680219551097302779357013886840362648341122567) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_652c6630ee6d0da5
  have hBridge17 : q11EdgeS003G009082F03AtanShifted.hi = N3.frac (83312710884920404819562551245440246045194453111324791565412448703194001453567318215884755790845886858231575407811990936842386462949328936287482960713019897) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_682159040692c564
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (83312710883013135150530916932962298225765695916306809662070427726576068595138441303931880754875986610465141981680219551097302779357013886840362648341122567 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (83312710883013135150530916932962298225765695916306809662070427726576068595138441303931880754875986610465141981680219551097302779357013886840362648341122567 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G009082F03AtanSeries.lo) = q11EdgeS003G009082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (83312710884920404819562551245440246045194453111324791565412448703194001453567318215884755790845886858231575407811990936842386462949328936287482960713019897 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (83312710884920404819562551245440246045194453111324791565412448703194001453567318215884755790845886858231575407811990936842386462949328936287482960713019897 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G009082F03AtanSeries.hi) = q11EdgeS003G009082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G009082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b6becaae72e0d962 : q11EdgeS003G009082F03AtanPositive.lo = N3.frac (61240181423749187102825031031415192944130206476489051967213205421897472687348921566848866803780116670775651208256496943184559965392034576616298848228899530687672715202219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G009082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d4f8eb8f25583792 : q11EdgeS003G009082F03AtanPositive.hi = N3.frac (61240181423785565384981345101309809442265868678025157075621606315652490501834504983258138250248724645437831616464773836455640057062828404987420159960994818411756080443733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G009082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F03AtanPositive_exact : atanP q11EdgeS003G009082F03AtanMagnitude = q11EdgeS003G009082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G009082F03AtanMagnitude q11EdgeS003G009082F03AtanReduced q11EdgeS003G009082F03AtanShifted q11EdgeS003G009082F03AtanPositive
    q11EdgeS003G009082F03AtanReduced_exact q11EdgeS003G009082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082F03AtanMagnitude = N3.frac (29710173949223602584621) (1180954454150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt7 : (1 : Int) * 1180954454150000000000 < (29710173949223602584621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28529219495073602584620 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G009082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G009082F03AtanShifted.lo = N3.frac (83312710883013135150530916932962298225765695916306809662070427726576068595138441303931880754875986610465141981680219551097302779357013886840362648341122567) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_652c6630ee6d0da5
  have hBridge24 : q11EdgeS003G009082F03AtanShifted.hi = N3.frac (83312710884920404819562551245440246045194453111324791565412448703194001453567318215884755790845886858231575407811990936842386462949328936287482960713019897) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_682159040692c564
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (83312710884920404819562551245440246045194453111324791565412448703194001453567318215884755790845886858231575407811990936842386462949328936287482960713019897 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61240181423749187102825031031415192944130206476489051967213205421897472687348921566848866803780116670775651208256496943184559965392034576616298848228899530687672715202219 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G009082F03AtanShifted.hi) = N3.frac (61240181423749187102825031031415192944130206476489051967213205421897472687348921566848866803780116670775651208256496943184559965392034576616298848228899530687672715202219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (83312710883013135150530916932962298225765695916306809662070427726576068595138441303931880754875986610465141981680219551097302779357013886840362648341122567 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61240181423785565384981345101309809442265868678025157075621606315652490501834504983258138250248724645437831616464773836455640057062828404987420159960994818411756080443733 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G009082F03AtanShifted.lo) = N3.frac (61240181423785565384981345101309809442265868678025157075621606315652490501834504983258138250248724645437831616464773836455640057062828404987420159960994818411756080443733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G009082F03AtanPositive.lo = N3.frac (61240181423749187102825031031415192944130206476489051967213205421897472687348921566848866803780116670775651208256496943184559965392034576616298848228899530687672715202219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b6becaae72e0d962
  have hBridge46 : q11EdgeS003G009082F03AtanPositive.hi = N3.frac (61240181423785565384981345101309809442265868678025157075621606315652490501834504983258138250248724645437831616464773836455640057062828404987420159960994818411756080443733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d4f8eb8f25583792
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (61240181423749187102825031031415192944130206476489051967213205421897472687348921566848866803780116670775651208256496943184559965392034576616298848228899530687672715202219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61240181423749187102825031031415192944130206476489051967213205421897472687348921566848866803780116670775651208256496943184559965392034576616298848228899530687672715202219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G009082F03AtanShifted.hi) = q11EdgeS003G009082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (61240181423785565384981345101309809442265868678025157075621606315652490501834504983258138250248724645437831616464773836455640057062828404987420159960994818411756080443733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61240181423785565384981345101309809442265868678025157075621606315652490501834504983258138250248724645437831616464773836455640057062828404987420159960994818411756080443733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G009082F03AtanShifted.lo) = q11EdgeS003G009082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G009082F03AtanValue_exact : atanI q11EdgeS003G009082F03AtanArgument = q11EdgeS003G009082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G009082F03AtanArgument q11EdgeS003G009082F03AtanMagnitude q11EdgeS003G009082F03AtanPositive q11EdgeS003G009082F03AtanValue
    q11EdgeS003G009082F03AtanMagnitude_exact q11EdgeS003G009082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082F03AtanArgument = N3.frac (29710173949223602584621) (1180954454150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt7 : (0 : Int) * 1180954454150000000000 ≤ (29710173949223602584621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29710173949223602584621 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G009082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G009082F03AtanPositive.lo = N3.frac (61240181423749187102825031031415192944130206476489051967213205421897472687348921566848866803780116670775651208256496943184559965392034576616298848228899530687672715202219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b6becaae72e0d962
  have hBridge10 : q11EdgeS003G009082F03AtanPositive.hi = N3.frac (61240181423785565384981345101309809442265868678025157075621606315652490501834504983258138250248724645437831616464773836455640057062828404987420159960994818411756080443733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d4f8eb8f25583792
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1683427158634 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (61240181423749187102825031031415192944130206476489051967213205421897472687348921566848866803780116670775651208256496943184559965392034576616298848228899530687672715202219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24344089015105245980226620533736690408193110771195531473433343534050110697168943194663042065272760092727180253764526132375563758818105338020515377690291749133473697234944 rfl
  have hInt13 : (61240181423749187102825031031415192944130206476489051967213205421897472687348921566848866803780116670775651208256496943184559965392034576616298848228899530687672715202219 : Int) * 1099511627776 < ((1683427158634 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15654250810383499282019508452157190834102527511142210888294862758237852317980949742814415972059149835349450249307832645459232063965479603951919389362508250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS003G009082F03AtanPositive.lo) = N3.frac (1683427158634) 1099511627776 := root129_rdn_cert (1683427158634 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1683427158636 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (61240181423785565384981345101309809442265868678025157075621606315652490501834504983258138250248724645437831616464773836455640057062828404987420159960994818411756080443733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24344093418999998984101714192249625652536167870007600397458007414683961943208327382122785133569394499109228307305660173162589686460884488968496439283463023354471207927807 rfl
  have hInt17 : (61240181423785565384981345101309809442265868678025157075621606315652490501834504983258138250248724645437831616464773836455640057062828404987420159960994818411756080443733 : Int) * 1099511627776 ≤ (1683427158636 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15654246406488746278144414793644255589759470412330141964270198877604001071941565555354672903762515428967402195766698604672206136322700453003938327769336976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS003G009082F03AtanPositive.hi) = N3.frac (1683427158636) 1099511627776 := root129_rup_cert (1683427158636 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G009082F03AtanValue.lo = N3.frac (841713579317) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G009082F03AtanValue.hi = N3.frac (420856789659) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1683427158634 : Int) * 549755813888 = (841713579317 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G009082F03AtanPositive.lo) = q11EdgeS003G009082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1683427158636 : Int) * 274877906944 = (420856789659 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G009082F03AtanPositive.hi) = q11EdgeS003G009082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G009082F03 : EV := ⟨⟨((5385746981697 : Rat) / 1099511627776), ((673218372713 : Rat) / 137438953472)⟩, ⟨((3897239426013 : Rat) / 2199023255552), ((3897239426015 : Rat) / 2199023255552)⟩, ⟨((841713579317 : Rat) / 549755813888), ((420856789659 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G009082F03AtU_exact : edge q11EdgeS003G009082F03U q11EdgeS003G009082Y = q11EdgeS003G009082F03 := by
  refine q11Edge082_exact q11EdgeS003G009082F03U q11EdgeS003G009082Y q11EdgeS003G009082F03LogArgument q11EdgeS003G009082F03AtanArgument q11EdgeS003G009082F03LogValue q11EdgeS003G009082F03AtanValue q11EdgeS003G009082F03
    q11EdgeS003G009082F03LogArgument_exact q11EdgeS003G009082F03AtanArgument_exact q11EdgeS003G009082F03LogValue_exact q11EdgeS003G009082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082F03U = N3.frac (29710173949223602584621) (5053189428987880645000) := rfl
  have hBridge5 : q11EdgeS003G009082Y = N3.frac (236190890830000000) (1010637885797576129) := rfl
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
  have hInt17 : 0 < (5053189428987880645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5053189428987880644999 rfl
  have hInt18 : (0 : Int) * 5053189428987880645000 ≤ (29710173949223602584621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29710173949223602584621 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G009082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1010637885797576129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1010637885797576128 rfl
  have hInt22 : (0 : Int) * 1010637885797576129 ≤ (236190890830000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 236190890830000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G009082F03LogValue.lo = N3.frac (3897239426013) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G009082F03LogValue.hi = N3.frac (3897239426015) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3897239426013 : Int) * (2199023255552 : Int) = (3897239426013 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F03LogValue.lo) = N3.frac (3897239426013) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3897239426015 : Int) * (2199023255552 : Int) = (3897239426015 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F03LogValue.hi) = N3.frac (3897239426015) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G009082F03AtanValue.lo = N3.frac (841713579317) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G009082F03AtanValue.hi = N3.frac (420856789659) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3897239426013 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1698216170461 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F03LogValue.lo) - (1 : Rat)) = N3.frac (1698216170461) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11112081069053881216320709591040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29710173949223602584621 : Int) * (1698216170461 : Int) * (11112081069053881216320709591040000 : Int) = (50454297827780671045449256313080281 : Int) * 5053189428987880645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F03LogValue.lo) - (1 : Rat))) = N3.frac (50454297827780671045449256313080281) (11112081069053881216320709591040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4340656667599172350125277184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (236190890830000000 : Int) * (841713579317 : Int) * (4340656667599172350125277184 : Int) = (1553164688457735101274296875 : Int) * 1010637885797576129 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G009082Y * q11EdgeS003G009082F03AtanValue.lo) = N3.frac (1553164688457735101274296875) (4340656667599172350125277184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11112081069053881216320709591040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4340656667599172350125277184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11112081069053881216320709591040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((50454297827780671045449256313080281 : Int) * 4340656667599172350125277184 + (1553164688457735101274296875 : Int) * 11112081069053881216320709591040000) * (11112081069053881216320709591040000 : Int) = (54430399430232472904711456313080281 : Int) * 11112081069053881216320709591040000 * 4340656667599172350125277184 := rfl
  have hBridge57 : ((q11EdgeS003G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082F03AtanValue.lo)) = N3.frac (54430399430232472904711456313080281) (11112081069053881216320709591040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3897239426015 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1698216170463 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F03LogValue.hi) - (1 : Rat)) = N3.frac (1698216170463) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11112081069053881216320709591040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29710173949223602584621 : Int) * (1698216170463 : Int) * (11112081069053881216320709591040000 : Int) = (50454297827840091393347703518249523 : Int) * 5053189428987880645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F03LogValue.hi) - (1 : Rat))) = N3.frac (50454297827840091393347703518249523) (11112081069053881216320709591040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2170328333799586175062638592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (236190890830000000 : Int) * (420856789659 : Int) * (2170328333799586175062638592 : Int) = (776582344229790171304453125 : Int) * 1010637885797576129 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G009082Y * q11EdgeS003G009082F03AtanValue.hi) = N3.frac (776582344229790171304453125) (2170328333799586175062638592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11112081069053881216320709591040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2170328333799586175062638592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11112081069053881216320709591040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((50454297827840091393347703518249523 : Int) * 2170328333799586175062638592 + (776582344229790171304453125 : Int) * 11112081069053881216320709591040000) * (11112081069053881216320709591040000 : Int) = (54430399430296617070426503518249523 : Int) * 11112081069053881216320709591040000 * 2170328333799586175062638592 := rfl
  have hBridge77 : ((q11EdgeS003G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082F03AtanValue.hi)) = N3.frac (54430399430296617070426503518249523) (11112081069053881216320709591040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11112081069053881216320709591040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5385746981697 : Int) * 11112081069053881216320709591040000 ≤ (54430399430232472904711456313080281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3455437290683454893452007682605056 rfl
  have hInt80 : (54430399430232472904711456313080281 : Int) * 1099511627776 < ((5385746981697 : Int)+1) * 11112081069053881216320709591040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7656643778370426322868701908434943 rfl
  have hBridge81 : (rdn ((q11EdgeS003G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082F03AtanValue.lo))) = N3.frac (5385746981697) 1099511627776 := root129_rdn_cert (5385746981697 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11112081069053881216320709591040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5385746981704 : Int)-1) * 11112081069053881216320709591040000 < (54430399430296617070426503518249523 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7310206934045211127840463124430847 rfl
  have hInt84 : (54430399430296617070426503518249523 : Int) * 1099511627776 ≤ (5385746981704 : Int) * 11112081069053881216320709591040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3801874135008670088480246466609152 rfl
  have hBridge85 : (rup ((q11EdgeS003G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082F03AtanValue.hi))) = N3.frac (5385746981704) 1099511627776 := root129_rup_cert (5385746981704 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G009082F03.g.lo = N3.frac (5385746981697) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5385746981697 : Int) * 1099511627776 = (5385746981697 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082F03AtanValue.lo))) = q11EdgeS003G009082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G009082F03.g.hi = N3.frac (673218372713) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5385746981704 : Int) * 137438953472 = (673218372713 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082F03AtanValue.hi))) = q11EdgeS003G009082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G009082F03.l.lo = N3.frac (3897239426013) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3897239426013 : Int) * 2199023255552 = (3897239426013 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F03LogValue.lo) = q11EdgeS003G009082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G009082F03.l.hi = N3.frac (3897239426015) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3897239426015 : Int) * 2199023255552 = (3897239426015 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F03LogValue.hi) = q11EdgeS003G009082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G009082F03.a.lo = N3.frac (841713579317) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (841713579317 : Int) * 549755813888 = (841713579317 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G009082F03AtanValue.lo = q11EdgeS003G009082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G009082F03.a.hi = N3.frac (420856789659) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (420856789659 : Int) * 274877906944 = (420856789659 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G009082F03AtanValue.hi = q11EdgeS003G009082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G009082F03_exact : edge (q11EdgeS003G009082X + frequencyEdge 3) q11EdgeS003G009082Y = q11EdgeS003G009082F03 := by
  rw [q11EdgeS003G009082F03U_exact]
  exact q11EdgeS003G009082F03AtU_exact

end Li2Lean.P0.Q11Data
end
