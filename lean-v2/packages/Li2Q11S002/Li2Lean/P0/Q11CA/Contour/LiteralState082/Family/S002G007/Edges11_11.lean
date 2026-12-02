/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G007.Coordinates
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
def q11EdgeS002G007082F02U : Rat := ((6146269124773276984349 : Rat) / 1255646916662387005000)
def q11EdgeS002G007082F02LogArgument : Rat := ((37813640398727793899156762175075883590953801 : Rat) / 1576649179323759456492209704392870025000000)
def q11EdgeS002G007082F02AtanArgument : Rat := ((6146269124773276984349 : Rat) / 192396061775000000000)
theorem q11EdgeS002G007082F02U_exact : q11EdgeS002G007082X + frequencyEdge 2 = q11EdgeS002G007082F02U := by
  have hBridge1 : q11EdgeS002G007082X = N3.frac (3007151833117309471849) (1255646916662387005000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007151833117309471849 : Int) * 2 + (5 : Int) * 1255646916662387005000) * (1255646916662387005000 : Int) = (6146269124773276984349 : Int) * 1255646916662387005000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G007082X + frequencyEdge 2) = N3.frac (6146269124773276984349) (1255646916662387005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G007082F02U = N3.frac (6146269124773276984349) (1255646916662387005000) := rfl
  have hInt9 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6146269124773276984349 : Int) * 1255646916662387005000 = (6146269124773276984349 : Int) * 1255646916662387005000 := rfl
  have hBridge12 : (q11EdgeS002G007082X + frequencyEdge 2) = q11EdgeS002G007082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G007082F02LogArgument_exact : q11EdgeS002G007082F02U ^ 2 + q11EdgeS002G007082Y ^ 2 = q11EdgeS002G007082F02LogArgument := by
  have hBridge1 : q11EdgeS002G007082F02U = N3.frac (6146269124773276984349) (1255646916662387005000) := rfl
  have hInt2 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6146269124773276984349 : Int) * (6146269124773276984349 : Int) * (1576649179323759456492209704392870025000000 : Int) = (37776624154141264283006137175075883590953801 : Int) * 1255646916662387005000 * 1255646916662387005000 := rfl
  have hBridge6 : (q11EdgeS002G007082F02U * q11EdgeS002G007082F02U) = N3.frac (37776624154141264283006137175075883590953801) (1576649179323759456492209704392870025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F02U ^ 2) = (q11EdgeS002G007082F02U * q11EdgeS002G007082F02U) := pow_two q11EdgeS002G007082F02U
  have hBridge8 : (q11EdgeS002G007082F02U ^ 2) = N3.frac (37776624154141264283006137175075883590953801) (1576649179323759456492209704392870025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
  have hInt10 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63065967172950378259688388175714801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38479212355000000 : Int) * (38479212355000000 : Int) * (63065967172950378259688388175714801 : Int) = (1480649783461184646025000000000000 : Int) * 251129383332477401 * 251129383332477401 := rfl
  have hBridge14 : (q11EdgeS002G007082Y * q11EdgeS002G007082Y) = N3.frac (1480649783461184646025000000000000) (63065967172950378259688388175714801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G007082Y ^ 2) = (q11EdgeS002G007082Y * q11EdgeS002G007082Y) := pow_two q11EdgeS002G007082Y
  have hBridge16 : (q11EdgeS002G007082Y ^ 2) = N3.frac (1480649783461184646025000000000000) (63065967172950378259688388175714801) := hBridge15.trans hBridge14
  have hInt17 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63065967172950378259688388175714801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((37776624154141264283006137175075883590953801 : Int) * 63065967172950378259688388175714801 + (1480649783461184646025000000000000 : Int) * 1576649179323759456492209704392870025000000) * (1576649179323759456492209704392870025000000 : Int) = (37813640398727793899156762175075883590953801 : Int) * 1576649179323759456492209704392870025000000 * 63065967172950378259688388175714801 := rfl
  have hBridge21 : ((q11EdgeS002G007082F02U ^ 2) + (q11EdgeS002G007082Y ^ 2)) = N3.frac (37813640398727793899156762175075883590953801) (1576649179323759456492209704392870025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G007082F02LogArgument = N3.frac (37813640398727793899156762175075883590953801) (1576649179323759456492209704392870025000000) := rfl
  have hInt23 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37813640398727793899156762175075883590953801 : Int) * 1576649179323759456492209704392870025000000 = (37813640398727793899156762175075883590953801 : Int) * 1576649179323759456492209704392870025000000 := rfl
  have hBridge26 : ((q11EdgeS002G007082F02U ^ 2) + (q11EdgeS002G007082Y ^ 2)) = q11EdgeS002G007082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G007082F02AtanArgument_exact : q11EdgeS002G007082F02U / q11EdgeS002G007082Y = q11EdgeS002G007082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G007082F02U = N3.frac (6146269124773276984349) (1255646916662387005000) := rfl
  have hBridge2 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (38479212355000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6146269124773276984349 : Int) * 251129383332477401 * (192396061775000000000 : Int) = (6146269124773276984349 : Int) * 1255646916662387005000 * (38479212355000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G007082F02U / q11EdgeS002G007082Y) = N3.frac (6146269124773276984349) (192396061775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G007082F02AtanArgument = N3.frac (6146269124773276984349) (192396061775000000000) := rfl
  have hInt10 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6146269124773276984349 : Int) * 192396061775000000000 = (6146269124773276984349 : Int) * 192396061775000000000 := rfl
  have hBridge13 : (q11EdgeS002G007082F02U / q11EdgeS002G007082Y) = q11EdgeS002G007082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G007082F02LogK : Int := 5
def q11EdgeS002G007082F02LogDown : Rat := ((206017103849 : Rat) / 274877906944)
def q11EdgeS002G007082F02LogUp : Rat := ((824068415397 : Rat) / 1099511627776)
def q11EdgeS002G007082F02LogY : Rat := ((-68860803095 : Rat) / 480895010793)
theorem q11EdgeS002G007082F02LogK_exact : logRed q11EdgeS002G007082F02LogArgument = q11EdgeS002G007082F02LogK := by
  have hBridge1 : q11EdgeS002G007082F02LogArgument = N3.frac (37813640398727793899156762175075883590953801) (1576649179323759456492209704392870025000000) := rfl
  have hInt2 : (1576649179323759456492209704392870025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-505864132001804201831721012534756378513799 : Int) * 37813640398727793899156762175075883590953801 + (12132416411325710816911717001486739660229650 : Int) * 1576649179323759456492209704392870025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G007082F02LogArgument.num = (37813640398727793899156762175075883590953801 : Int) ∧ q11EdgeS002G007082F02LogArgument.den = (1576649179323759456492209704392870025000000 : Nat) := N3.canonical hInt2 (-505864132001804201831721012534756378513799) (12132416411325710816911717001486739660229650) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 37813640398727793899156762175075883590953801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (37813640398727793899156762175075883590953801 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 37813640398727793899156762175075883590953801 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1576649179323759456492209704392870025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1576649179323759456492209704392870025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1576649179323759456492209704392870025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25226386869180151303875355270285920400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37813640398727793899156762175075883590953801 : Int) * 1 * (25226386869180151303875355270285920400000000 : Int) = (37813640398727793899156762175075883590953801 : Int) * 1576649179323759456492209704392870025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G007082F02LogArgument / pow2z (4 : Int)) = N3.frac (37813640398727793899156762175075883590953801) (25226386869180151303875355270285920400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25226386869180151303875355270285920400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25226386869180151303875355270285920399999999 rfl
  have hInt41 : (4 : Int) * 25226386869180151303875355270285920400000000 < (37813640398727793899156762175075883590953801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12535373719462776481968865444083969172861402 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G007082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G007082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G007082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37813640398727793899156762175075883590953801 : Int) - (Nat.log2 1576649179323759456492209704392870025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G007082F02LogArgument (4) he hBridge42
theorem q11EdgeS002G007082F02LogDown_exact : rdn (q11EdgeS002G007082F02LogArgument / pow2z q11EdgeS002G007082F02LogK) = q11EdgeS002G007082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G007082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G007082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G007082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F02LogArgument = N3.frac (37813640398727793899156762175075883590953801) (1576649179323759456492209704392870025000000) := rfl
  have hInt10 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50452773738360302607750710540571840800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37813640398727793899156762175075883590953801 : Int) * 1 * (50452773738360302607750710540571840800000000 : Int) = (37813640398727793899156762175075883590953801 : Int) * 1576649179323759456492209704392870025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F02LogArgument / pow2z q11EdgeS002G007082F02LogK) = N3.frac (37813640398727793899156762175075883590953801) (50452773738360302607750710540571840800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50452773738360302607750710540571840800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (824068415396 : Int) * 50452773738360302607750710540571840800000000 ≤ (37813640398727793899156762175075883590953801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38012680315118989953279647656320929124376576 rfl
  have hInt18 : (37813640398727793899156762175075883590953801 : Int) * 1099511627776 < ((824068415396 : Int)+1) * 50452773738360302607750710540571840800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12440093423241312654471062884250911675623423 rfl
  have hBridge19 : (rdn (q11EdgeS002G007082F02LogArgument / pow2z q11EdgeS002G007082F02LogK)) = N3.frac (824068415396) 1099511627776 := root129_rdn_cert (824068415396 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G007082F02LogDown = N3.frac (206017103849) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (824068415396 : Int) * 274877906944 = (206017103849 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G007082F02LogArgument / pow2z q11EdgeS002G007082F02LogK)) = q11EdgeS002G007082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G007082F02LogUp_exact : rup (q11EdgeS002G007082F02LogArgument / pow2z q11EdgeS002G007082F02LogK) = q11EdgeS002G007082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G007082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G007082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G007082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F02LogArgument = N3.frac (37813640398727793899156762175075883590953801) (1576649179323759456492209704392870025000000) := rfl
  have hInt10 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50452773738360302607750710540571840800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37813640398727793899156762175075883590953801 : Int) * 1 * (50452773738360302607750710540571840800000000 : Int) = (37813640398727793899156762175075883590953801 : Int) * 1576649179323759456492209704392870025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F02LogArgument / pow2z q11EdgeS002G007082F02LogK) = N3.frac (37813640398727793899156762175075883590953801) (50452773738360302607750710540571840800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50452773738360302607750710540571840800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((824068415397 : Int)-1) * 50452773738360302607750710540571840800000000 < (37813640398727793899156762175075883590953801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38012680315118989953279647656320929124376575 rfl
  have hInt18 : (37813640398727793899156762175075883590953801 : Int) * 1099511627776 ≤ (824068415397 : Int) * 50452773738360302607750710540571840800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12440093423241312654471062884250911675623424 rfl
  have hBridge19 : (rup (q11EdgeS002G007082F02LogArgument / pow2z q11EdgeS002G007082F02LogK)) = N3.frac (824068415397) 1099511627776 := root129_rup_cert (824068415397 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G007082F02LogUp = N3.frac (824068415397) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (824068415397 : Int) * 1099511627776 = (824068415397 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G007082F02LogArgument / pow2z q11EdgeS002G007082F02LogK)) = q11EdgeS002G007082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G007082F02LogY_exact : logCoordinate q11EdgeS002G007082F02LogDown = q11EdgeS002G007082F02LogY := by
  have hBridge1 : q11EdgeS002G007082F02LogDown = N3.frac (206017103849) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((206017103849 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-68860803095 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G007082F02LogDown - (1 : Rat)) = N3.frac (-68860803095) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((206017103849 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (480895010793 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G007082F02LogDown + (1 : Rat)) = N3.frac (480895010793) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (480895010793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (480895010793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-68860803095 : Int) * 274877906944 * (480895010793 : Int) = (-68860803095 : Int) * 274877906944 * (480895010793 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G007082F02LogDown - (1 : Rat)) / (q11EdgeS002G007082F02LogDown + (1 : Rat))) = N3.frac (-68860803095) (480895010793) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G007082F02LogDown = ((q11EdgeS002G007082F02LogDown - (1 : Rat)) / (q11EdgeS002G007082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G007082F02LogDown = N3.frac (-68860803095) (480895010793) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G007082F02LogY = N3.frac (-68860803095) (480895010793) := rfl
  have hInt23 : (480895010793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (480895010793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-68860803095 : Int) * 480895010793 = (-68860803095 : Int) * 480895010793 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G007082F02LogDown = q11EdgeS002G007082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G007082F02LogH0 : Rat := ((7326396206611158665960955302546390178322946051163449565319758567627465656561466232651979244392894335354121878980116164 : Rat) / 7276045375568802685443447708487456151006488614253979956942545490527672265226923516643281841884514541023164567128911739)
def q11EdgeS002G007082F02LogH1 : Rat := ((10618483002901710866537063167055702590874316397978367904862752216508292838579136852304182768057 : Rat) / 31462617905036672653725319874086111075462246426034100356349507658673922498705799909077387025611)
def q11EdgeS002G007082F02LogH2 : Rat := ((138073536919570001070731778569496809735924510875569000399289647118933664 : Rat) / 680243370088211807829875159048009291973647218913458291361804078484322695)
def q11EdgeS002G007082F02LogH3 : Rat := ((597832460896882586298144980411235357464143225111 : Rat) / 4118051851399489913950376243184454120944103549677)
def q11EdgeS002G007082F02LogH4 : Rat := ((287392935254176745065396 : Rat) / 2543860125461595451377339)
def q11EdgeS002G007082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G007082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G007082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G007082F02LogP1 : Rat := ((4741810202888361579025 : Rat) / 231260011405599586488849)
def q11EdgeS002G007082F02LogP2 : Rat := ((22484764000216164801760334721187791319950625 : Rat) / 53481192875318050830524366794603300272001344801)
def q11EdgeS002G007082F02LogP3 : Rat := ((106618483345761940913536970344484531491315839181819776210035640625 : Rat) / 12368061274331123778725002891781987126793585798426514388396437790624049)
def q11EdgeS002G007082F02LogP4 : Rat := ((505564612145416829105422548755346659829652597231857024728658275966150048007152437890625 : Rat) / 2860237991366970241247756352189646461405658766003100032395409787152174772609618173552489729601)
def q11EdgeS002G007082F02LogP5 : Rat := ((2397291436090434804939247362429846947229010074807346318057802945269011042510028463056650479374643865244140625 : Rat) / 661458670506254789585767973498859650091498964932179996085685953684333842293356683331207440171319503729378597011719249)
def q11EdgeS002G007082F02LogP6 : Rat := ((11367500990950516358225211669386087419752320897911697193857114379362093891506182956556775631885576758216161055022970332754150390625 : Rat) / 152968939685609221445208149679610740345025735262865443532255592589551637143306405706706225038037150220355021074765543716468901313212857154401)
theorem q11EdgeS002G007082F02LogH6_exact : hsum (q11EdgeS002G007082F02LogY ^ 2) 6 0 = q11EdgeS002G007082F02LogH6 := by
  have hBridge1 : q11EdgeS002G007082F02LogY = N3.frac (-68860803095) (480895010793) := rfl
  have hInt2 : (480895010793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480895010793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231260011405599586488849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68860803095 : Int) * (-68860803095 : Int) * (231260011405599586488849 : Int) = (4741810202888361579025 : Int) * 480895010793 * 480895010793 := rfl
  have hBridge6 : (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogY) = N3.frac (4741810202888361579025) (231260011405599586488849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F02LogY ^ 2) = (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogY) := pow_two q11EdgeS002G007082F02LogY
  have hBridge8 : (q11EdgeS002G007082F02LogY ^ 2) = N3.frac (4741810202888361579025) (231260011405599586488849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G007082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G007082F02LogH5_exact : hsum (q11EdgeS002G007082F02LogY ^ 2) 5 1 = q11EdgeS002G007082F02LogH5 := by
  have hBridge1 : q11EdgeS002G007082F02LogY = N3.frac (-68860803095) (480895010793) := rfl
  have hInt2 : (480895010793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480895010793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231260011405599586488849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68860803095 : Int) * (-68860803095 : Int) * (231260011405599586488849 : Int) = (4741810202888361579025 : Int) * 480895010793 * 480895010793 := rfl
  have hBridge6 : (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogY) = N3.frac (4741810202888361579025) (231260011405599586488849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F02LogY ^ 2) = (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogY) := pow_two q11EdgeS002G007082F02LogY
  have hBridge8 : (q11EdgeS002G007082F02LogY ^ 2) = N3.frac (4741810202888361579025) (231260011405599586488849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (231260011405599586488849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4741810202888361579025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 231260011405599586488849 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G007082F02LogY ^ 2) * q11EdgeS002G007082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G007082F02LogY ^ 2) * q11EdgeS002G007082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G007082F02LogY ^ 2) * q11EdgeS002G007082F02LogH6)) = q11EdgeS002G007082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082F02LogY ^ 2) 5 0 q11EdgeS002G007082F02LogH6 q11EdgeS002G007082F02LogH5 q11EdgeS002G007082F02LogH6_exact hBridge32
theorem q11EdgeS002G007082F02LogH4_exact : hsum (q11EdgeS002G007082F02LogY ^ 2) 4 2 = q11EdgeS002G007082F02LogH4 := by
  have hBridge1 : q11EdgeS002G007082F02LogY = N3.frac (-68860803095) (480895010793) := rfl
  have hInt2 : (480895010793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480895010793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231260011405599586488849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68860803095 : Int) * (-68860803095 : Int) * (231260011405599586488849 : Int) = (4741810202888361579025 : Int) * 480895010793 * 480895010793 := rfl
  have hBridge6 : (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogY) = N3.frac (4741810202888361579025) (231260011405599586488849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F02LogY ^ 2) = (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogY) := pow_two q11EdgeS002G007082F02LogY
  have hBridge8 : (q11EdgeS002G007082F02LogY ^ 2) = N3.frac (4741810202888361579025) (231260011405599586488849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F02LogH4 = N3.frac (287392935254176745065396) (2543860125461595451377339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (231260011405599586488849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2543860125461595451377339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4741810202888361579025 : Int) * (1 : Int) * (2543860125461595451377339 : Int) = (4741810202888361579025 : Int) * 231260011405599586488849 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G007082F02LogY ^ 2) * q11EdgeS002G007082F02LogH5) = N3.frac (4741810202888361579025) (2543860125461595451377339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2543860125461595451377339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2543860125461595451377339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2543860125461595451377339 + (4741810202888361579025 : Int) * 9) * (2543860125461595451377339 : Int) = (287392935254176745065396 : Int) * 9 * 2543860125461595451377339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G007082F02LogY ^ 2) * q11EdgeS002G007082F02LogH5)) = N3.frac (287392935254176745065396) (2543860125461595451377339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2543860125461595451377339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2543860125461595451377339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (287392935254176745065396 : Int) * 2543860125461595451377339 = (287392935254176745065396 : Int) * 2543860125461595451377339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G007082F02LogY ^ 2) * q11EdgeS002G007082F02LogH5)) = q11EdgeS002G007082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082F02LogY ^ 2) 4 1 q11EdgeS002G007082F02LogH5 q11EdgeS002G007082F02LogH4 q11EdgeS002G007082F02LogH5_exact hBridge32
theorem q11EdgeS002G007082F02LogH3_exact : hsum (q11EdgeS002G007082F02LogY ^ 2) 3 3 = q11EdgeS002G007082F02LogH3 := by
  have hBridge1 : q11EdgeS002G007082F02LogY = N3.frac (-68860803095) (480895010793) := rfl
  have hInt2 : (480895010793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480895010793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231260011405599586488849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68860803095 : Int) * (-68860803095 : Int) * (231260011405599586488849 : Int) = (4741810202888361579025 : Int) * 480895010793 * 480895010793 := rfl
  have hBridge6 : (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogY) = N3.frac (4741810202888361579025) (231260011405599586488849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F02LogY ^ 2) = (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogY) := pow_two q11EdgeS002G007082F02LogY
  have hBridge8 : (q11EdgeS002G007082F02LogY ^ 2) = N3.frac (4741810202888361579025) (231260011405599586488849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F02LogH3 = N3.frac (597832460896882586298144980411235357464143225111) (4118051851399489913950376243184454120944103549677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082F02LogH4 = N3.frac (287392935254176745065396) (2543860125461595451377339) := rfl
  have hInt19 : (231260011405599586488849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2543860125461595451377339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (588293121628498559135768034740636302992014792811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4741810202888361579025 : Int) * (287392935254176745065396 : Int) * (588293121628498559135768034740636302992014792811 : Int) = (1362762752626289594625277952942722067446918900 : Int) * 231260011405599586488849 * 2543860125461595451377339 := rfl
  have hBridge23 : ((q11EdgeS002G007082F02LogY ^ 2) * q11EdgeS002G007082F02LogH4) = N3.frac (1362762752626289594625277952942722067446918900) (588293121628498559135768034740636302992014792811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (588293121628498559135768034740636302992014792811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4118051851399489913950376243184454120944103549677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 588293121628498559135768034740636302992014792811 + (1362762752626289594625277952942722067446918900 : Int) * 7) * (4118051851399489913950376243184454120944103549677 : Int) = (597832460896882586298144980411235357464143225111 : Int) * 7 * 588293121628498559135768034740636302992014792811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G007082F02LogY ^ 2) * q11EdgeS002G007082F02LogH4)) = N3.frac (597832460896882586298144980411235357464143225111) (4118051851399489913950376243184454120944103549677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4118051851399489913950376243184454120944103549677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4118051851399489913950376243184454120944103549677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (597832460896882586298144980411235357464143225111 : Int) * 4118051851399489913950376243184454120944103549677 = (597832460896882586298144980411235357464143225111 : Int) * 4118051851399489913950376243184454120944103549677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G007082F02LogY ^ 2) * q11EdgeS002G007082F02LogH4)) = q11EdgeS002G007082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082F02LogY ^ 2) 3 2 q11EdgeS002G007082F02LogH4 q11EdgeS002G007082F02LogH3 q11EdgeS002G007082F02LogH4_exact hBridge32
theorem q11EdgeS002G007082F02LogH2_exact : hsum (q11EdgeS002G007082F02LogY ^ 2) 2 4 = q11EdgeS002G007082F02LogH2 := by
  have hBridge1 : q11EdgeS002G007082F02LogY = N3.frac (-68860803095) (480895010793) := rfl
  have hInt2 : (480895010793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480895010793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231260011405599586488849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68860803095 : Int) * (-68860803095 : Int) * (231260011405599586488849 : Int) = (4741810202888361579025 : Int) * 480895010793 * 480895010793 := rfl
  have hBridge6 : (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogY) = N3.frac (4741810202888361579025) (231260011405599586488849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F02LogY ^ 2) = (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogY) := pow_two q11EdgeS002G007082F02LogY
  have hBridge8 : (q11EdgeS002G007082F02LogY ^ 2) = N3.frac (4741810202888361579025) (231260011405599586488849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F02LogH2 = N3.frac (138073536919570001070731778569496809735924510875569000399289647118933664) (680243370088211807829875159048009291973647218913458291361804078484322695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082F02LogH3 = N3.frac (597832460896882586298144980411235357464143225111) (4118051851399489913950376243184454120944103549677) := rfl
  have hInt19 : (231260011405599586488849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4118051851399489913950376243184454120944103549677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (136048674017642361565975031809601858394729443782691658272360815696864539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4741810202888361579025 : Int) * (597832460896882586298144980411235357464143225111 : Int) * (136048674017642361565975031809601858394729443782691658272360815696864539 : Int) = (404972580385527900951349351978990268239013418575468425385766284413825 : Int) * 231260011405599586488849 * 4118051851399489913950376243184454120944103549677 := rfl
  have hBridge23 : ((q11EdgeS002G007082F02LogY ^ 2) * q11EdgeS002G007082F02LogH3) = N3.frac (404972580385527900951349351978990268239013418575468425385766284413825) (136048674017642361565975031809601858394729443782691658272360815696864539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (136048674017642361565975031809601858394729443782691658272360815696864539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (680243370088211807829875159048009291973647218913458291361804078484322695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 136048674017642361565975031809601858394729443782691658272360815696864539 + (404972580385527900951349351978990268239013418575468425385766284413825 : Int) * 5) * (680243370088211807829875159048009291973647218913458291361804078484322695 : Int) = (138073536919570001070731778569496809735924510875569000399289647118933664 : Int) * 5 * 136048674017642361565975031809601858394729443782691658272360815696864539 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G007082F02LogY ^ 2) * q11EdgeS002G007082F02LogH3)) = N3.frac (138073536919570001070731778569496809735924510875569000399289647118933664) (680243370088211807829875159048009291973647218913458291361804078484322695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (680243370088211807829875159048009291973647218913458291361804078484322695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (680243370088211807829875159048009291973647218913458291361804078484322695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (138073536919570001070731778569496809735924510875569000399289647118933664 : Int) * 680243370088211807829875159048009291973647218913458291361804078484322695 = (138073536919570001070731778569496809735924510875569000399289647118933664 : Int) * 680243370088211807829875159048009291973647218913458291361804078484322695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G007082F02LogY ^ 2) * q11EdgeS002G007082F02LogH3)) = q11EdgeS002G007082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082F02LogY ^ 2) 2 3 q11EdgeS002G007082F02LogH3 q11EdgeS002G007082F02LogH2 q11EdgeS002G007082F02LogH3_exact hBridge32
theorem q11EdgeS002G007082F02LogH1_exact : hsum (q11EdgeS002G007082F02LogY ^ 2) 1 5 = q11EdgeS002G007082F02LogH1 := by
  have hBridge1 : q11EdgeS002G007082F02LogY = N3.frac (-68860803095) (480895010793) := rfl
  have hInt2 : (480895010793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480895010793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231260011405599586488849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68860803095 : Int) * (-68860803095 : Int) * (231260011405599586488849 : Int) = (4741810202888361579025 : Int) * 480895010793 * 480895010793 := rfl
  have hBridge6 : (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogY) = N3.frac (4741810202888361579025) (231260011405599586488849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F02LogY ^ 2) = (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogY) := pow_two q11EdgeS002G007082F02LogY
  have hBridge8 : (q11EdgeS002G007082F02LogY ^ 2) = N3.frac (4741810202888361579025) (231260011405599586488849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F02LogH1 = N3.frac (10618483002901710866537063167055702590874316397978367904862752216508292838579136852304182768057) (31462617905036672653725319874086111075462246426034100356349507658673922498705799909077387025611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082F02LogH2 = N3.frac (138073536919570001070731778569496809735924510875569000399289647118933664) (680243370088211807829875159048009291973647218913458291361804078484322695) := rfl
  have hInt19 : (231260011405599586488849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (680243370088211807829875159048009291973647218913458291361804078484322695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31462617905036672653725319874086111075462246426034100356349507658673922498705799909077387025611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4741810202888361579025 : Int) * (138073536919570001070731778569496809735924510875569000399289647118933664 : Int) * (31462617905036672653725319874086111075462246426034100356349507658673922498705799909077387025611 : Int) = (130943701222819981961956542360332232386900922633667786079582996950318672343870215945053759520 : Int) * 231260011405599586488849 * 680243370088211807829875159048009291973647218913458291361804078484322695 := rfl
  have hBridge23 : ((q11EdgeS002G007082F02LogY ^ 2) * q11EdgeS002G007082F02LogH2) = N3.frac (130943701222819981961956542360332232386900922633667786079582996950318672343870215945053759520) (31462617905036672653725319874086111075462246426034100356349507658673922498705799909077387025611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31462617905036672653725319874086111075462246426034100356349507658673922498705799909077387025611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31462617905036672653725319874086111075462246426034100356349507658673922498705799909077387025611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31462617905036672653725319874086111075462246426034100356349507658673922498705799909077387025611 + (130943701222819981961956542360332232386900922633667786079582996950318672343870215945053759520 : Int) * 3) * (31462617905036672653725319874086111075462246426034100356349507658673922498705799909077387025611 : Int) = (10618483002901710866537063167055702590874316397978367904862752216508292838579136852304182768057 : Int) * 3 * 31462617905036672653725319874086111075462246426034100356349507658673922498705799909077387025611 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G007082F02LogY ^ 2) * q11EdgeS002G007082F02LogH2)) = N3.frac (10618483002901710866537063167055702590874316397978367904862752216508292838579136852304182768057) (31462617905036672653725319874086111075462246426034100356349507658673922498705799909077387025611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31462617905036672653725319874086111075462246426034100356349507658673922498705799909077387025611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31462617905036672653725319874086111075462246426034100356349507658673922498705799909077387025611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10618483002901710866537063167055702590874316397978367904862752216508292838579136852304182768057 : Int) * 31462617905036672653725319874086111075462246426034100356349507658673922498705799909077387025611 = (10618483002901710866537063167055702590874316397978367904862752216508292838579136852304182768057 : Int) * 31462617905036672653725319874086111075462246426034100356349507658673922498705799909077387025611 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G007082F02LogY ^ 2) * q11EdgeS002G007082F02LogH2)) = q11EdgeS002G007082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082F02LogY ^ 2) 1 4 q11EdgeS002G007082F02LogH2 q11EdgeS002G007082F02LogH1 q11EdgeS002G007082F02LogH2_exact hBridge32
theorem q11EdgeS002G007082F02LogH0_exact : hsum (q11EdgeS002G007082F02LogY ^ 2) 0 6 = q11EdgeS002G007082F02LogH0 := by
  have hBridge1 : q11EdgeS002G007082F02LogY = N3.frac (-68860803095) (480895010793) := rfl
  have hInt2 : (480895010793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480895010793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231260011405599586488849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68860803095 : Int) * (-68860803095 : Int) * (231260011405599586488849 : Int) = (4741810202888361579025 : Int) * 480895010793 * 480895010793 := rfl
  have hBridge6 : (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogY) = N3.frac (4741810202888361579025) (231260011405599586488849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F02LogY ^ 2) = (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogY) := pow_two q11EdgeS002G007082F02LogY
  have hBridge8 : (q11EdgeS002G007082F02LogY ^ 2) = N3.frac (4741810202888361579025) (231260011405599586488849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F02LogH0 = N3.frac (7326396206611158665960955302546390178322946051163449565319758567627465656561466232651979244392894335354121878980116164) (7276045375568802685443447708487456151006488614253979956942545490527672265226923516643281841884514541023164567128911739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082F02LogH1 = N3.frac (10618483002901710866537063167055702590874316397978367904862752216508292838579136852304182768057) (31462617905036672653725319874086111075462246426034100356349507658673922498705799909077387025611) := rfl
  have hInt19 : (231260011405599586488849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31462617905036672653725319874086111075462246426034100356349507658673922498705799909077387025611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7276045375568802685443447708487456151006488614253979956942545490527672265226923516643281841884514541023164567128911739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4741810202888361579025 : Int) * (10618483002901710866537063167055702590874316397978367904862752216508292838579136852304182768057 : Int) * (7276045375568802685443447708487456151006488614253979956942545490527672265226923516643281841884514541023164567128911739 : Int) = (50350831042355980517507594058934027316457436909469608377213077099793391334542716008697402508379794330957311851204425 : Int) * 231260011405599586488849 * 31462617905036672653725319874086111075462246426034100356349507658673922498705799909077387025611 := rfl
  have hBridge23 : ((q11EdgeS002G007082F02LogY ^ 2) * q11EdgeS002G007082F02LogH1) = N3.frac (50350831042355980517507594058934027316457436909469608377213077099793391334542716008697402508379794330957311851204425) (7276045375568802685443447708487456151006488614253979956942545490527672265226923516643281841884514541023164567128911739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7276045375568802685443447708487456151006488614253979956942545490527672265226923516643281841884514541023164567128911739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7276045375568802685443447708487456151006488614253979956942545490527672265226923516643281841884514541023164567128911739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7276045375568802685443447708487456151006488614253979956942545490527672265226923516643281841884514541023164567128911739 + (50350831042355980517507594058934027316457436909469608377213077099793391334542716008697402508379794330957311851204425 : Int) * 1) * (7276045375568802685443447708487456151006488614253979956942545490527672265226923516643281841884514541023164567128911739 : Int) = (7326396206611158665960955302546390178322946051163449565319758567627465656561466232651979244392894335354121878980116164 : Int) * 1 * 7276045375568802685443447708487456151006488614253979956942545490527672265226923516643281841884514541023164567128911739 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G007082F02LogY ^ 2) * q11EdgeS002G007082F02LogH1)) = N3.frac (7326396206611158665960955302546390178322946051163449565319758567627465656561466232651979244392894335354121878980116164) (7276045375568802685443447708487456151006488614253979956942545490527672265226923516643281841884514541023164567128911739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7276045375568802685443447708487456151006488614253979956942545490527672265226923516643281841884514541023164567128911739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7276045375568802685443447708487456151006488614253979956942545490527672265226923516643281841884514541023164567128911739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7326396206611158665960955302546390178322946051163449565319758567627465656561466232651979244392894335354121878980116164 : Int) * 7276045375568802685443447708487456151006488614253979956942545490527672265226923516643281841884514541023164567128911739 = (7326396206611158665960955302546390178322946051163449565319758567627465656561466232651979244392894335354121878980116164 : Int) * 7276045375568802685443447708487456151006488614253979956942545490527672265226923516643281841884514541023164567128911739 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G007082F02LogY ^ 2) * q11EdgeS002G007082F02LogH1)) = q11EdgeS002G007082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082F02LogY ^ 2) 0 5 q11EdgeS002G007082F02LogH1 q11EdgeS002G007082F02LogH0 q11EdgeS002G007082F02LogH1_exact hBridge32
theorem q11EdgeS002G007082F02LogP0_exact : (q11EdgeS002G007082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G007082F02LogP0 := by
  have hBridge1 : q11EdgeS002G007082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G007082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G007082F02LogP1_exact : (q11EdgeS002G007082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G007082F02LogP1 := by
  have hBridge1 : q11EdgeS002G007082F02LogP1 = N3.frac (4741810202888361579025) (231260011405599586488849) := rfl
  have hBridge2 : q11EdgeS002G007082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G007082F02LogY = N3.frac (-68860803095) (480895010793) := rfl
  have hInt4 : (480895010793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480895010793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231260011405599586488849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68860803095 : Int) * (-68860803095 : Int) * (231260011405599586488849 : Int) = (4741810202888361579025 : Int) * 480895010793 * 480895010793 := rfl
  have hBridge8 : (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogY) = N3.frac (4741810202888361579025) (231260011405599586488849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F02LogY ^ 2) = (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogY) := pow_two q11EdgeS002G007082F02LogY
  have hBridge10 : (q11EdgeS002G007082F02LogY ^ 2) = N3.frac (4741810202888361579025) (231260011405599586488849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231260011405599586488849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (231260011405599586488849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4741810202888361579025 : Int) * (231260011405599586488849 : Int) = (4741810202888361579025 : Int) * 1 * 231260011405599586488849 := rfl
  have hBridge15 : (q11EdgeS002G007082F02LogP0 * (q11EdgeS002G007082F02LogY ^ 2)) = N3.frac (4741810202888361579025) (231260011405599586488849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (231260011405599586488849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (231260011405599586488849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4741810202888361579025 : Int) * 231260011405599586488849 = (4741810202888361579025 : Int) * 231260011405599586488849 := rfl
  have hBridge19 : (q11EdgeS002G007082F02LogP0 * (q11EdgeS002G007082F02LogY ^ 2)) = q11EdgeS002G007082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F02LogY ^ 2) 0 q11EdgeS002G007082F02LogP0 q11EdgeS002G007082F02LogP1 q11EdgeS002G007082F02LogP0_exact hBridge19
theorem q11EdgeS002G007082F02LogP2_exact : (q11EdgeS002G007082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G007082F02LogP2 := by
  have hBridge1 : q11EdgeS002G007082F02LogP2 = N3.frac (22484764000216164801760334721187791319950625) (53481192875318050830524366794603300272001344801) := rfl
  have hBridge2 : q11EdgeS002G007082F02LogP1 = N3.frac (4741810202888361579025) (231260011405599586488849) := rfl
  have hBridge3 : q11EdgeS002G007082F02LogY = N3.frac (-68860803095) (480895010793) := rfl
  have hInt4 : (480895010793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480895010793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231260011405599586488849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68860803095 : Int) * (-68860803095 : Int) * (231260011405599586488849 : Int) = (4741810202888361579025 : Int) * 480895010793 * 480895010793 := rfl
  have hBridge8 : (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogY) = N3.frac (4741810202888361579025) (231260011405599586488849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F02LogY ^ 2) = (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogY) := pow_two q11EdgeS002G007082F02LogY
  have hBridge10 : (q11EdgeS002G007082F02LogY ^ 2) = N3.frac (4741810202888361579025) (231260011405599586488849) := hBridge9.trans hBridge8
  have hInt11 : (231260011405599586488849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231260011405599586488849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53481192875318050830524366794603300272001344801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4741810202888361579025 : Int) * (4741810202888361579025 : Int) * (53481192875318050830524366794603300272001344801 : Int) = (22484764000216164801760334721187791319950625 : Int) * 231260011405599586488849 * 231260011405599586488849 := rfl
  have hBridge15 : (q11EdgeS002G007082F02LogP1 * (q11EdgeS002G007082F02LogY ^ 2)) = N3.frac (22484764000216164801760334721187791319950625) (53481192875318050830524366794603300272001344801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53481192875318050830524366794603300272001344801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53481192875318050830524366794603300272001344801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22484764000216164801760334721187791319950625 : Int) * 53481192875318050830524366794603300272001344801 = (22484764000216164801760334721187791319950625 : Int) * 53481192875318050830524366794603300272001344801 := rfl
  have hBridge19 : (q11EdgeS002G007082F02LogP1 * (q11EdgeS002G007082F02LogY ^ 2)) = q11EdgeS002G007082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F02LogY ^ 2) 1 q11EdgeS002G007082F02LogP1 q11EdgeS002G007082F02LogP2 q11EdgeS002G007082F02LogP1_exact hBridge19
theorem q11EdgeS002G007082F02LogP3_exact : (q11EdgeS002G007082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G007082F02LogP3 := by
  have hBridge1 : q11EdgeS002G007082F02LogP3 = N3.frac (106618483345761940913536970344484531491315839181819776210035640625) (12368061274331123778725002891781987126793585798426514388396437790624049) := rfl
  have hBridge2 : q11EdgeS002G007082F02LogP2 = N3.frac (22484764000216164801760334721187791319950625) (53481192875318050830524366794603300272001344801) := rfl
  have hBridge3 : q11EdgeS002G007082F02LogY = N3.frac (-68860803095) (480895010793) := rfl
  have hInt4 : (480895010793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480895010793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231260011405599586488849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68860803095 : Int) * (-68860803095 : Int) * (231260011405599586488849 : Int) = (4741810202888361579025 : Int) * 480895010793 * 480895010793 := rfl
  have hBridge8 : (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogY) = N3.frac (4741810202888361579025) (231260011405599586488849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F02LogY ^ 2) = (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogY) := pow_two q11EdgeS002G007082F02LogY
  have hBridge10 : (q11EdgeS002G007082F02LogY ^ 2) = N3.frac (4741810202888361579025) (231260011405599586488849) := hBridge9.trans hBridge8
  have hInt11 : (53481192875318050830524366794603300272001344801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231260011405599586488849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12368061274331123778725002891781987126793585798426514388396437790624049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22484764000216164801760334721187791319950625 : Int) * (4741810202888361579025 : Int) * (12368061274331123778725002891781987126793585798426514388396437790624049 : Int) = (106618483345761940913536970344484531491315839181819776210035640625 : Int) * 53481192875318050830524366794603300272001344801 * 231260011405599586488849 := rfl
  have hBridge15 : (q11EdgeS002G007082F02LogP2 * (q11EdgeS002G007082F02LogY ^ 2)) = N3.frac (106618483345761940913536970344484531491315839181819776210035640625) (12368061274331123778725002891781987126793585798426514388396437790624049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12368061274331123778725002891781987126793585798426514388396437790624049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12368061274331123778725002891781987126793585798426514388396437790624049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (106618483345761940913536970344484531491315839181819776210035640625 : Int) * 12368061274331123778725002891781987126793585798426514388396437790624049 = (106618483345761940913536970344484531491315839181819776210035640625 : Int) * 12368061274331123778725002891781987126793585798426514388396437790624049 := rfl
  have hBridge19 : (q11EdgeS002G007082F02LogP2 * (q11EdgeS002G007082F02LogY ^ 2)) = q11EdgeS002G007082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F02LogY ^ 2) 2 q11EdgeS002G007082F02LogP2 q11EdgeS002G007082F02LogP3 q11EdgeS002G007082F02LogP2_exact hBridge19
theorem q11EdgeS002G007082F02LogP4_exact : (q11EdgeS002G007082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G007082F02LogP4 := by
  have hBridge1 : q11EdgeS002G007082F02LogP4 = N3.frac (505564612145416829105422548755346659829652597231857024728658275966150048007152437890625) (2860237991366970241247756352189646461405658766003100032395409787152174772609618173552489729601) := rfl
  have hBridge2 : q11EdgeS002G007082F02LogP3 = N3.frac (106618483345761940913536970344484531491315839181819776210035640625) (12368061274331123778725002891781987126793585798426514388396437790624049) := rfl
  have hBridge3 : q11EdgeS002G007082F02LogY = N3.frac (-68860803095) (480895010793) := rfl
  have hInt4 : (480895010793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480895010793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231260011405599586488849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68860803095 : Int) * (-68860803095 : Int) * (231260011405599586488849 : Int) = (4741810202888361579025 : Int) * 480895010793 * 480895010793 := rfl
  have hBridge8 : (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogY) = N3.frac (4741810202888361579025) (231260011405599586488849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F02LogY ^ 2) = (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogY) := pow_two q11EdgeS002G007082F02LogY
  have hBridge10 : (q11EdgeS002G007082F02LogY ^ 2) = N3.frac (4741810202888361579025) (231260011405599586488849) := hBridge9.trans hBridge8
  have hInt11 : (12368061274331123778725002891781987126793585798426514388396437790624049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231260011405599586488849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2860237991366970241247756352189646461405658766003100032395409787152174772609618173552489729601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (106618483345761940913536970344484531491315839181819776210035640625 : Int) * (4741810202888361579025 : Int) * (2860237991366970241247756352189646461405658766003100032395409787152174772609618173552489729601 : Int) = (505564612145416829105422548755346659829652597231857024728658275966150048007152437890625 : Int) * 12368061274331123778725002891781987126793585798426514388396437790624049 * 231260011405599586488849 := rfl
  have hBridge15 : (q11EdgeS002G007082F02LogP3 * (q11EdgeS002G007082F02LogY ^ 2)) = N3.frac (505564612145416829105422548755346659829652597231857024728658275966150048007152437890625) (2860237991366970241247756352189646461405658766003100032395409787152174772609618173552489729601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2860237991366970241247756352189646461405658766003100032395409787152174772609618173552489729601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2860237991366970241247756352189646461405658766003100032395409787152174772609618173552489729601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (505564612145416829105422548755346659829652597231857024728658275966150048007152437890625 : Int) * 2860237991366970241247756352189646461405658766003100032395409787152174772609618173552489729601 = (505564612145416829105422548755346659829652597231857024728658275966150048007152437890625 : Int) * 2860237991366970241247756352189646461405658766003100032395409787152174772609618173552489729601 := rfl
  have hBridge19 : (q11EdgeS002G007082F02LogP3 * (q11EdgeS002G007082F02LogY ^ 2)) = q11EdgeS002G007082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F02LogY ^ 2) 3 q11EdgeS002G007082F02LogP3 q11EdgeS002G007082F02LogP4 q11EdgeS002G007082F02LogP3_exact hBridge19
theorem q11EdgeS002G007082F02LogP5_exact : (q11EdgeS002G007082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G007082F02LogP5 := by
  have hBridge1 : q11EdgeS002G007082F02LogP5 = N3.frac (2397291436090434804939247362429846947229010074807346318057802945269011042510028463056650479374643865244140625) (661458670506254789585767973498859650091498964932179996085685953684333842293356683331207440171319503729378597011719249) := rfl
  have hBridge2 : q11EdgeS002G007082F02LogP4 = N3.frac (505564612145416829105422548755346659829652597231857024728658275966150048007152437890625) (2860237991366970241247756352189646461405658766003100032395409787152174772609618173552489729601) := rfl
  have hBridge3 : q11EdgeS002G007082F02LogY = N3.frac (-68860803095) (480895010793) := rfl
  have hInt4 : (480895010793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480895010793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231260011405599586488849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68860803095 : Int) * (-68860803095 : Int) * (231260011405599586488849 : Int) = (4741810202888361579025 : Int) * 480895010793 * 480895010793 := rfl
  have hBridge8 : (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogY) = N3.frac (4741810202888361579025) (231260011405599586488849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F02LogY ^ 2) = (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogY) := pow_two q11EdgeS002G007082F02LogY
  have hBridge10 : (q11EdgeS002G007082F02LogY ^ 2) = N3.frac (4741810202888361579025) (231260011405599586488849) := hBridge9.trans hBridge8
  have hInt11 : (2860237991366970241247756352189646461405658766003100032395409787152174772609618173552489729601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231260011405599586488849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (661458670506254789585767973498859650091498964932179996085685953684333842293356683331207440171319503729378597011719249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (505564612145416829105422548755346659829652597231857024728658275966150048007152437890625 : Int) * (4741810202888361579025 : Int) * (661458670506254789585767973498859650091498964932179996085685953684333842293356683331207440171319503729378597011719249 : Int) = (2397291436090434804939247362429846947229010074807346318057802945269011042510028463056650479374643865244140625 : Int) * 2860237991366970241247756352189646461405658766003100032395409787152174772609618173552489729601 * 231260011405599586488849 := rfl
  have hBridge15 : (q11EdgeS002G007082F02LogP4 * (q11EdgeS002G007082F02LogY ^ 2)) = N3.frac (2397291436090434804939247362429846947229010074807346318057802945269011042510028463056650479374643865244140625) (661458670506254789585767973498859650091498964932179996085685953684333842293356683331207440171319503729378597011719249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (661458670506254789585767973498859650091498964932179996085685953684333842293356683331207440171319503729378597011719249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (661458670506254789585767973498859650091498964932179996085685953684333842293356683331207440171319503729378597011719249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2397291436090434804939247362429846947229010074807346318057802945269011042510028463056650479374643865244140625 : Int) * 661458670506254789585767973498859650091498964932179996085685953684333842293356683331207440171319503729378597011719249 = (2397291436090434804939247362429846947229010074807346318057802945269011042510028463056650479374643865244140625 : Int) * 661458670506254789585767973498859650091498964932179996085685953684333842293356683331207440171319503729378597011719249 := rfl
  have hBridge19 : (q11EdgeS002G007082F02LogP4 * (q11EdgeS002G007082F02LogY ^ 2)) = q11EdgeS002G007082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F02LogY ^ 2) 4 q11EdgeS002G007082F02LogP4 q11EdgeS002G007082F02LogP5 q11EdgeS002G007082F02LogP4_exact hBridge19
theorem q11EdgeS002G007082F02LogP6_exact : (q11EdgeS002G007082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G007082F02LogP6 := by
  have hBridge1 : q11EdgeS002G007082F02LogP6 = N3.frac (11367500990950516358225211669386087419752320897911697193857114379362093891506182956556775631885576758216161055022970332754150390625) (152968939685609221445208149679610740345025735262865443532255592589551637143306405706706225038037150220355021074765543716468901313212857154401) := rfl
  have hBridge2 : q11EdgeS002G007082F02LogP5 = N3.frac (2397291436090434804939247362429846947229010074807346318057802945269011042510028463056650479374643865244140625) (661458670506254789585767973498859650091498964932179996085685953684333842293356683331207440171319503729378597011719249) := rfl
  have hBridge3 : q11EdgeS002G007082F02LogY = N3.frac (-68860803095) (480895010793) := rfl
  have hInt4 : (480895010793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480895010793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231260011405599586488849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68860803095 : Int) * (-68860803095 : Int) * (231260011405599586488849 : Int) = (4741810202888361579025 : Int) * 480895010793 * 480895010793 := rfl
  have hBridge8 : (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogY) = N3.frac (4741810202888361579025) (231260011405599586488849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F02LogY ^ 2) = (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogY) := pow_two q11EdgeS002G007082F02LogY
  have hBridge10 : (q11EdgeS002G007082F02LogY ^ 2) = N3.frac (4741810202888361579025) (231260011405599586488849) := hBridge9.trans hBridge8
  have hInt11 : (661458670506254789585767973498859650091498964932179996085685953684333842293356683331207440171319503729378597011719249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231260011405599586488849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (152968939685609221445208149679610740345025735262865443532255592589551637143306405706706225038037150220355021074765543716468901313212857154401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2397291436090434804939247362429846947229010074807346318057802945269011042510028463056650479374643865244140625 : Int) * (4741810202888361579025 : Int) * (152968939685609221445208149679610740345025735262865443532255592589551637143306405706706225038037150220355021074765543716468901313212857154401 : Int) = (11367500990950516358225211669386087419752320897911697193857114379362093891506182956556775631885576758216161055022970332754150390625 : Int) * 661458670506254789585767973498859650091498964932179996085685953684333842293356683331207440171319503729378597011719249 * 231260011405599586488849 := rfl
  have hBridge15 : (q11EdgeS002G007082F02LogP5 * (q11EdgeS002G007082F02LogY ^ 2)) = N3.frac (11367500990950516358225211669386087419752320897911697193857114379362093891506182956556775631885576758216161055022970332754150390625) (152968939685609221445208149679610740345025735262865443532255592589551637143306405706706225038037150220355021074765543716468901313212857154401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (152968939685609221445208149679610740345025735262865443532255592589551637143306405706706225038037150220355021074765543716468901313212857154401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (152968939685609221445208149679610740345025735262865443532255592589551637143306405706706225038037150220355021074765543716468901313212857154401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11367500990950516358225211669386087419752320897911697193857114379362093891506182956556775631885576758216161055022970332754150390625 : Int) * 152968939685609221445208149679610740345025735262865443532255592589551637143306405706706225038037150220355021074765543716468901313212857154401 = (11367500990950516358225211669386087419752320897911697193857114379362093891506182956556775631885576758216161055022970332754150390625 : Int) * 152968939685609221445208149679610740345025735262865443532255592589551637143306405706706225038037150220355021074765543716468901313212857154401 := rfl
  have hBridge19 : (q11EdgeS002G007082F02LogP5 * (q11EdgeS002G007082F02LogY ^ 2)) = q11EdgeS002G007082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F02LogY ^ 2) 5 q11EdgeS002G007082F02LogP5 q11EdgeS002G007082F02LogP6 q11EdgeS002G007082F02LogP5_exact hBridge19
def q11EdgeS002G007082F02LogPositive : QI := ⟨((1746776570545 : Rat) / 549755813888), ((873388285285 : Rat) / 274877906944)⟩
theorem q11EdgeS002G007082F02LogPositive_exact : logPos q11EdgeS002G007082F02LogArgument q11EdgeS002G007082F02LogK = q11EdgeS002G007082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G007082F02LogArgument q11EdgeS002G007082F02LogK q11EdgeS002G007082F02LogDown q11EdgeS002G007082F02LogUp q11EdgeS002G007082F02LogY q11EdgeS002G007082F02LogH0 q11EdgeS002G007082F02LogP6 q11EdgeS002G007082F02LogPositive
    q11EdgeS002G007082F02LogDown_exact q11EdgeS002G007082F02LogUp_exact q11EdgeS002G007082F02LogY_exact q11EdgeS002G007082F02LogH0_exact q11EdgeS002G007082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082F02LogDown = N3.frac (206017103849) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G007082F02LogUp = N3.frac (824068415397) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G007082F02LogY = N3.frac (-68860803095) (480895010793) := rfl
  have hBridge7 : q11EdgeS002G007082F02LogH0 = N3.frac (7326396206611158665960955302546390178322946051163449565319758567627465656561466232651979244392894335354121878980116164) (7276045375568802685443447708487456151006488614253979956942545490527672265226923516643281841884514541023164567128911739) := rfl
  have hBridge8 : q11EdgeS002G007082F02LogP6 = N3.frac (11367500990950516358225211669386087419752320897911697193857114379362093891506182956556775631885576758216161055022970332754150390625) (152968939685609221445208149679610740345025735262865443532255592589551637143306405706706225038037150220355021074765543716468901313212857154401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (206017103849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206017103848 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G007082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (480895010793 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 480895010792 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-68860803095 : Int) * 1 < (0 : Int) * 480895010793 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68860803094 rfl
  have hBridge16 : q11EdgeS002G007082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G007082F02LogY) = N3.frac (68860803095) (480895010793) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-68860803095) (480895010793))
  have hInt18 : (480895010793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7276045375568802685443447708487456151006488614253979956942545490527672265226923516643281841884514541023164567128911739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3499013919414517105930414169764206343443379579964699305037091088948198433251468143130356536483994539664900165772473183748749399027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-68860803095 : Int) * (7326396206611158665960955302546390178322946051163449565319758567627465656561466232651979244392894335354121878980116164 : Int) * (3499013919414517105930414169764206343443379579964699305037091088948198433251468143130356536483994539664900165772473183748749399027 : Int) = (-504501526579405934126540222046743126172538325349474096178447235438334153890354021011139402410165979643961083805081198589430727580 : Int) * 480895010793 * 7276045375568802685443447708487456151006488614253979956942545490527672265226923516643281841884514541023164567128911739 := rfl
  have hBridge22 : (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogH0) = N3.frac (-504501526579405934126540222046743126172538325349474096178447235438334153890354021011139402410165979643961083805081198589430727580) (3499013919414517105930414169764206343443379579964699305037091088948198433251468143130356536483994539664900165772473183748749399027) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3499013919414517105930414169764206343443379579964699305037091088948198433251468143130356536483994539664900165772473183748749399027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3499013919414517105930414169764206343443379579964699305037091088948198433251468143130356536483994539664900165772473183748749399027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-504501526579405934126540222046743126172538325349474096178447235438334153890354021011139402410165979643961083805081198589430727580 : Int) * (3499013919414517105930414169764206343443379579964699305037091088948198433251468143130356536483994539664900165772473183748749399027 : Int) = (-1009003053158811868253080444093486252345076650698948192356894470876668307780708042022278804820331959287922167610162397178861455160 : Int) * 1 * 3499013919414517105930414169764206343443379579964699305037091088948198433251468143130356536483994539664900165772473183748749399027 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogH0)) = N3.frac (-1009003053158811868253080444093486252345076650698948192356894470876668307780708042022278804820331959287922167610162397178861455160) (3499013919414517105930414169764206343443379579964699305037091088948198433251468143130356536483994539664900165772473183748749399027) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (480895010793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (152968939685609221445208149679610740345025735262865443532255592589551637143306405706706225038037150220355021074765543716468901313212857154401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (73561999901104812573673700198307966470259871503098438159550785241987045363061153660032526882147162190752590188041118605475825628866348814772036162449993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68860803095 : Int) * (11367500990950516358225211669386087419752320897911697193857114379362093891506182956556775631885576758216161055022970332754150390625 : Int) * (73561999901104812573673700198307966470259871503098438159550785241987045363061153660032526882147162190752590188041118605475825628866348814772036162449993 : Int) = (782775247420060883832322784430291605344021183020350977163458796842146279169909557546501065975366904718031489856744220785810179092845458984375 : Int) * 480895010793 * 152968939685609221445208149679610740345025735262865443532255592589551637143306405706706225038037150220355021074765543716468901313212857154401 := rfl
  have hBridge32 : ((-q11EdgeS002G007082F02LogY) * q11EdgeS002G007082F02LogP6) = N3.frac (782775247420060883832322784430291605344021183020350977163458796842146279169909557546501065975366904718031489856744220785810179092845458984375) (73561999901104812573673700198307966470259871503098438159550785241987045363061153660032526882147162190752590188041118605475825628866348814772036162449993) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (480895010793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (480895010793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (231260011405599586488849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-68860803095 : Int) * (-68860803095 : Int) * (231260011405599586488849 : Int) = (4741810202888361579025 : Int) * 480895010793 * 480895010793 := rfl
  have hBridge37 : (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogY) = N3.frac (4741810202888361579025) (231260011405599586488849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G007082F02LogY ^ 2) = (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogY) := pow_two q11EdgeS002G007082F02LogY
  have hBridge39 : (q11EdgeS002G007082F02LogY ^ 2) = N3.frac (4741810202888361579025) (231260011405599586488849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (231260011405599586488849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (231260011405599586488849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 231260011405599586488849 - (4741810202888361579025 : Int) * 1) * (231260011405599586488849 : Int) = (226518201202711224909824 : Int) * 1 * 231260011405599586488849 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G007082F02LogY ^ 2)) = N3.frac (226518201202711224909824) (231260011405599586488849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (73561999901104812573673700198307966470259871503098438159550785241987045363061153660032526882147162190752590188041118605475825628866348814772036162449993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (231260011405599586488849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (72053667182638616881829528640852921970496517152114586513748324329045233803399062209199269959862802303747365762744064672829838443280702864004522933485568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (226518201202711224909824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (782775247420060883832322784430291605344021183020350977163458796842146279169909557546501065975366904718031489856744220785810179092845458984375 : Int) * 231260011405599586488849 * (72053667182638616881829528640852921970496517152114586513748324329045233803399062209199269959862802303747365762744064672829838443280702864004522933485568 : Int) = (782775247420060883832322784430291605344021183020350977163458796842146279169909557546501065975366904718031489856744220785810179092845458984375 : Int) * 73561999901104812573673700198307966470259871503098438159550785241987045363061153660032526882147162190752590188041118605475825628866348814772036162449993 * (226518201202711224909824 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G007082F02LogY) * q11EdgeS002G007082F02LogP6) / ((1 : Rat) - (q11EdgeS002G007082F02LogY ^ 2))) = N3.frac (782775247420060883832322784430291605344021183020350977163458796842146279169909557546501065975366904718031489856744220785810179092845458984375) (72053667182638616881829528640852921970496517152114586513748324329045233803399062209199269959862802303747365762744064672829838443280702864004522933485568) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (72053667182638616881829528640852921970496517152114586513748324329045233803399062209199269959862802303747365762744064672829838443280702864004522933485568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (36026833591319308440914764320426460985248258576057293256874162164522616901699531104599634979931401151873682881372032336414919221640351432002261466742784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (782775247420060883832322784430291605344021183020350977163458796842146279169909557546501065975366904718031489856744220785810179092845458984375 : Int) * (36026833591319308440914764320426460985248258576057293256874162164522616901699531104599634979931401151873682881372032336414919221640351432002261466742784 : Int) = (782775247420060883832322784430291605344021183020350977163458796842146279169909557546501065975366904718031489856744220785810179092845458984375 : Int) * 1 * 72053667182638616881829528640852921970496517152114586513748324329045233803399062209199269959862802303747365762744064672829838443280702864004522933485568 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G007082F02LogY) * q11EdgeS002G007082F02LogP6) / ((1 : Rat) - (q11EdgeS002G007082F02LogY ^ 2)))) = N3.frac (782775247420060883832322784430291605344021183020350977163458796842146279169909557546501065975366904718031489856744220785810179092845458984375) (36026833591319308440914764320426460985248258576057293256874162164522616901699531104599634979931401151873682881372032336414919221640351432002261466742784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G007082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G007082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G007082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G007082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((824068415397 : Int) * 274877906944 - (206017103849 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G007082F02LogUp - q11EdgeS002G007082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (824068415396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (206017103849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (824068415396 : Int) = (1 : Int) * 1099511627776 * (206017103849 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G007082F02LogUp - q11EdgeS002G007082F02LogDown) / q11EdgeS002G007082F02LogDown) = N3.frac (1) (824068415396) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3499013919414517105930414169764206343443379579964699305037091088948198433251468143130356536483994539664900165772473183748749399027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (36026833591319308440914764320426460985248258576057293256874162164522616901699531104599634979931401151873682881372032336414919221640351432002261466742784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (396295169504512392850062407524691070837730844336630225825615783809748785918694842150595984779245412670610511695092355700564111438043865752024876134170624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1009003053158811868253080444093486252345076650698948192356894470876668307780708042022278804820331959287922167610162397178861455160 : Int) * 36026833591319308440914764320426460985248258576057293256874162164522616901699531104599634979931401151873682881372032336414919221640351432002261466742784 - (782775247420060883832322784430291605344021183020350977163458796842146279169909557546501065975366904718031489856744220785810179092845458984375 : Int) * 3499013919414517105930414169764206343443379579964699305037091088948198433251468143130356536483994539664900165772473183748749399027) * (396295169504512392850062407524691070837730844336630225825615783809748785918694842150595984779245412670610511695092355700564111438043865752024876134170624 : Int) = (-114278778313399365990476574192560105385525020023977498720972334609099627337944223554993462148804616255713912604648861921907608751511368226403880258574045 : Int) * 3499013919414517105930414169764206343443379579964699305037091088948198433251468143130356536483994539664900165772473183748749399027 * 36026833591319308440914764320426460985248258576057293256874162164522616901699531104599634979931401151873682881372032336414919221640351432002261466742784 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082F02LogY) * q11EdgeS002G007082F02LogP6) / ((1 : Rat) - (q11EdgeS002G007082F02LogY ^ 2))))) = N3.frac (-114278778313399365990476574192560105385525020023977498720972334609099627337944223554993462148804616255713912604648861921907608751511368226403880258574045) (396295169504512392850062407524691070837730844336630225825615783809748785918694842150595984779245412670610511695092355700564111438043865752024876134170624) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G007082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (396295169504512392850062407524691070837730844336630225825615783809748785918694842150595984779245412670610511695092355700564111438043865752024876134170624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (37793652487231482777601471664876086314938625749266645987092569714522245971555217948016737440037289874135066194066272325569544929317843032076346982400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-114278778313399365990476574192560105385525020023977498720972334609099627337944223554993462148804616255713912604648861921907608751511368226403880258574045 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 396295169504512392850062407524691070837730844336630225825615783809748785918694842150595984779245412670610511695092355700564111438043865752024876134170624) * (37793652487231482777601471664876086314938625749266645987092569714522245971555217948016737440037289874135066194066272325569544929317843032076346982400000000000000000000 : Int) = (120084344744157080883810167385758222729883889710297095785061530731409128356116751384027350297981929529952791965724644223414708507217107676341527635703677809557718688179 : Int) * 396295169504512392850062407524691070837730844336630225825615783809748785918694842150595984779245412670610511695092355700564111438043865752024876134170624 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082F02LogY) * q11EdgeS002G007082F02LogP6) / ((1 : Rat) - (q11EdgeS002G007082F02LogY ^ 2))))) + ((q11EdgeS002G007082F02LogK : Rat) * L2.lo)) = N3.frac (120084344744157080883810167385758222729883889710297095785061530731409128356116751384027350297981929529952791965724644223414708507217107676341527635703677809557718688179) (37793652487231482777601471664876086314938625749266645987092569714522245971555217948016737440037289874135066194066272325569544929317843032076346982400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3499013919414517105930414169764206343443379579964699305037091088948198433251468143130356536483994539664900165772473183748749399027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (36026833591319308440914764320426460985248258576057293256874162164522616901699531104599634979931401151873682881372032336414919221640351432002261466742784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (132098389834837464283354135841563690279243614778876741941871927936582928639564947383531994926415137556870170565030785233521370479347955250674958711390208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1009003053158811868253080444093486252345076650698948192356894470876668307780708042022278804820331959287922167610162397178861455160 : Int) * 36026833591319308440914764320426460985248258576057293256874162164522616901699531104599634979931401151873682881372032336414919221640351432002261466742784 + (782775247420060883832322784430291605344021183020350977163458796842146279169909557546501065975366904718031489856744220785810179092845458984375 : Int) * 3499013919414517105930414169764206343443379579964699305037091088948198433251468143130356536483994539664900165772473183748749399027) * (132098389834837464283354135841563690279243614778876741941871927936582928639564947383531994926415137556870170565030785233521370479347955250674958711390208 : Int) = (-38092926098726103515745078249416334709352868235469677564841537703834511269139001804418483960927197601418613566950723048353078631407848095453760053639265 : Int) * 3499013919414517105930414169764206343443379579964699305037091088948198433251468143130356536483994539664900165772473183748749399027 * 36026833591319308440914764320426460985248258576057293256874162164522616901699531104599634979931401151873682881372032336414919221640351432002261466742784 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082F02LogY) * q11EdgeS002G007082F02LogP6) / ((1 : Rat) - (q11EdgeS002G007082F02LogY ^ 2))))) = N3.frac (-38092926098726103515745078249416334709352868235469677564841537703834511269139001804418483960927197601418613566950723048353078631407848095453760053639265) (132098389834837464283354135841563690279243614778876741941871927936582928639564947383531994926415137556870170565030785233521370479347955250674958711390208) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (132098389834837464283354135841563690279243614778876741941871927936582928639564947383531994926415137556870170565030785233521370479347955250674958711390208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (824068415396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (132098389834837464283354135841563690279243614778876741941871927936582928639564947383531994926415137556870170565030785233521370479347955250674958711390208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-38092926098726103515745078249416334709352868235469677564841537703834511269139001804418483960927197601418613566950723048353078631407848095453760053639265 : Int) * 824068415396 + (1 : Int) * 132098389834837464283354135841563690279243614778876741941871927936582928639564947383531994926415137556870170565030785233521370479347955250674958711390208) * (132098389834837464283354135841563690279243614778876741941871927936582928639564947383531994926415137556870170565030785233521370479347955250674958711390208 : Int) = (-38092926098565803245322314191415228613236897480520503598722469966772023436669609385123193351660736498602415301614154290901369288461310737056740115282017 : Int) * 132098389834837464283354135841563690279243614778876741941871927936582928639564947383531994926415137556870170565030785233521370479347955250674958711390208 * 824068415396 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082F02LogY) * q11EdgeS002G007082F02LogP6) / ((1 : Rat) - (q11EdgeS002G007082F02LogY ^ 2))))) + ((q11EdgeS002G007082F02LogUp - q11EdgeS002G007082F02LogDown) / q11EdgeS002G007082F02LogDown)) = N3.frac (-38092926098565803245322314191415228613236897480520503598722469966772023436669609385123193351660736498602415301614154290901369288461310737056740115282017) (132098389834837464283354135841563690279243614778876741941871927936582928639564947383531994926415137556870170565030785233521370479347955250674958711390208) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G007082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (132098389834837464283354135841563690279243614778876741941871927936582928639564947383531994926415137556870170565030785233521370479347955250674958711390208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (12597884162410494259200490554958695438312875249755548662364189904840748657185072649338912480012429958045022064688757441856514976439281010692115660800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-38092926098565803245322314191415228613236897480520503598722469966772023436669609385123193351660736498602415301614154290901369288461310737056740115282017 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 132098389834837464283354135841563690279243614778876741941871927936582928639564947383531994926415137556870170565030785233521370479347955250674958711390208) * (12597884162410494259200490554958695438312875249755548662364189904840748657185072649338912480012429958045022064688757441856514976439281010692115660800000000000000000000 : Int) = (40028114915281756995668805701978210547198357104895411121945710990036242482137624782284140735752832996325729195474607834010746234933209634844825022737961131957628526447 : Int) * 132098389834837464283354135841563690279243614778876741941871927936582928639564947383531994926415137556870170565030785233521370479347955250674958711390208 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082F02LogY) * q11EdgeS002G007082F02LogP6) / ((1 : Rat) - (q11EdgeS002G007082F02LogY ^ 2))))) + ((q11EdgeS002G007082F02LogUp - q11EdgeS002G007082F02LogDown) / q11EdgeS002G007082F02LogDown)) + ((q11EdgeS002G007082F02LogK : Rat) * L2.hi)) = N3.frac (40028114915281756995668805701978210547198357104895411121945710990036242482137624782284140735752832996325729195474607834010746234933209634844825022737961131957628526447) (12597884162410494259200490554958695438312875249755548662364189904840748657185072649338912480012429958045022064688757441856514976439281010692115660800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (37793652487231482777601471664876086314938625749266645987092569714522245971555217948016737440037289874135066194066272325569544929317843032076346982400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3493553141090 : Int) * 37793652487231482777601471664876086314938625749266645987092569714522245971555217948016737440037289874135066194066272325569544929317843032076346982400000000000000000000 ≤ (120084344744157080883810167385758222729883889710297095785061530731409128356116751384027350297981929529952791965724644223414708507217107676341527635703677809557718688179 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31064491966750636259566822531598957928771003022101756040901566450917865879595393102190418796305593474501166864358752810604549355046390182776576760657405464787659259904 rfl
  have hInt115 : (120084344744157080883810167385758222729883889710297095785061530731409128356116751384027350297981929529952791965724644223414708507217107676341527635703677809557718688179 : Int) * 1099511627776 < ((3493553141090 : Int)+1) * 37793652487231482777601471664876086314938625749266645987092569714522245971555217948016737440037289874135066194066272325569544929317843032076346982400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6729160520480846518034649133277128386167622727164889946191003263604380091959824845826318643731696399633899329707519514964995574271452849299770221742594535212340740095 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082F02LogY) * q11EdgeS002G007082F02LogP6) / ((1 : Rat) - (q11EdgeS002G007082F02LogY ^ 2))))) + ((q11EdgeS002G007082F02LogK : Rat) * L2.lo))) = N3.frac (3493553141090) 1099511627776 := root129_rdn_cert (3493553141090 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (12597884162410494259200490554958695438312875249755548662364189904840748657185072649338912480012429958045022064688757441856514976439281010692115660800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3493553141140 : Int)-1) * 12597884162410494259200490554958695438312875249755548662364189904840748657185072649338912480012429958045022064688757441856514976439281010692115660800000000000000000000 < (40028114915281756995668805701978210547198357104895411121945710990036242482137624782284140735752832996325729195474607834010746234933209634844825022737961131957628526447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11786722817683310122280861114141561306342089626477734910890515896475592663678821387434454901173117150481137071707155776829887838324818711177206854951674574473235791871 rfl
  have hInt119 : (40028114915281756995668805701978210547198357104895411121945710990036242482137624782284140735752832996325729195474607834010746234933209634844825022737961131957628526447 : Int) * 1099511627776 ≤ (3493553141140 : Int) * 12597884162410494259200490554958695438312875249755548662364189904840748657185072649338912480012429958045022064688757441856514976439281010692115660800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 811161344727184136919629440817134131970785623277813751473674008365155993506251261904457578839312807563884992981601665026627138114462299514908805848325425526764208128 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082F02LogY) * q11EdgeS002G007082F02LogP6) / ((1 : Rat) - (q11EdgeS002G007082F02LogY ^ 2))))) + ((q11EdgeS002G007082F02LogUp - q11EdgeS002G007082F02LogDown) / q11EdgeS002G007082F02LogDown)) + ((q11EdgeS002G007082F02LogK : Rat) * L2.hi))) = N3.frac (3493553141140) 1099511627776 := root129_rup_cert (3493553141140 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G007082F02LogPositive.lo = N3.frac (1746776570545) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G007082F02LogPositive.hi = N3.frac (873388285285) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3493553141090 : Int) * 549755813888 = (1746776570545 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082F02LogY) * q11EdgeS002G007082F02LogP6) / ((1 : Rat) - (q11EdgeS002G007082F02LogY ^ 2))))) + ((q11EdgeS002G007082F02LogK : Rat) * L2.lo))) = q11EdgeS002G007082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3493553141140 : Int) * 274877906944 = (873388285285 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G007082F02LogY * q11EdgeS002G007082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082F02LogY) * q11EdgeS002G007082F02LogP6) / ((1 : Rat) - (q11EdgeS002G007082F02LogY ^ 2))))) + ((q11EdgeS002G007082F02LogUp - q11EdgeS002G007082F02LogDown) / q11EdgeS002G007082F02LogDown)) + ((q11EdgeS002G007082F02LogK : Rat) * L2.hi))) = q11EdgeS002G007082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G007082F02LogValue : QI := ⟨((1746776570545 : Rat) / 549755813888), ((873388285285 : Rat) / 274877906944)⟩
theorem q11EdgeS002G007082F02LogValue_exact : logI q11EdgeS002G007082F02LogArgument = q11EdgeS002G007082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G007082F02LogArgument q11EdgeS002G007082F02LogK q11EdgeS002G007082F02LogPositive q11EdgeS002G007082F02LogValue q11EdgeS002G007082F02LogK_exact q11EdgeS002G007082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082F02LogArgument = N3.frac (37813640398727793899156762175075883590953801) (1576649179323759456492209704392870025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1576649179323759456492209704392870025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1576649179323759456492209704392870024999999 rfl
  have hInt7 : (0 : Int) * 1576649179323759456492209704392870025000000 < (37813640398727793899156762175075883590953801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37813640398727793899156762175075883590953800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G007082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G007082F02LogPositive.lo = N3.frac (1746776570545) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G007082F02LogPositive.hi = N3.frac (873388285285) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G007082F02LogValue.lo = N3.frac (1746776570545) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G007082F02LogValue.hi = N3.frac (873388285285) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1746776570545 : Int) * 549755813888 = (1746776570545 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G007082F02LogPositive.lo = q11EdgeS002G007082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (873388285285 : Int) * 274877906944 = (873388285285 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G007082F02LogPositive.hi = q11EdgeS002G007082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G007082F02AtanMagnitude : Rat := ((6146269124773276984349 : Rat) / 192396061775000000000)
def q11EdgeS002G007082F02AtanReduced : Rat := ((192396061775000000000 : Rat) / 6146269124773276984349)
def q11EdgeS002G007082F02AtanRatio : Rat := ((192396061775000000000 : Rat) / 6146269124773276984349)
def q11EdgeS002G007082F02AtanDown : Rat := ((34417905035 : Rat) / 1099511627776)
def q11EdgeS002G007082F02AtanUp : Rat := ((8604476259 : Rat) / 274877906944)
def q11EdgeS002G007082F02AtanIndex : Nat := 0
theorem q11EdgeS002G007082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G007082F02AtanArgument = q11EdgeS002G007082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G007082F02AtanArgument = N3.frac (6146269124773276984349) (192396061775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt5 : (0 : Int) * 192396061775000000000 ≤ (6146269124773276984349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6146269124773276984349 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G007082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G007082F02AtanMagnitude = N3.frac (6146269124773276984349) (192396061775000000000) := rfl
  have hInt8 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6146269124773276984349 : Int) * 192396061775000000000 = (6146269124773276984349 : Int) * 192396061775000000000 := rfl
  have hBridge11 : q11EdgeS002G007082F02AtanArgument = q11EdgeS002G007082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G007082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G007082F02AtanMagnitude = q11EdgeS002G007082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G007082F02AtanMagnitude = N3.frac (6146269124773276984349) (192396061775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt5 : (1 : Int) * 192396061775000000000 < (6146269124773276984349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5953873062998276984348 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G007082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6146269124773276984349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6146269124773276984349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 192396061775000000000 * (6146269124773276984349 : Int) = (192396061775000000000 : Int) * 1 * (6146269124773276984349 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G007082F02AtanMagnitude) = N3.frac (192396061775000000000) (6146269124773276984349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G007082F02AtanReduced = N3.frac (192396061775000000000) (6146269124773276984349) := rfl
  have hInt14 : (6146269124773276984349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6146269124773276984349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (192396061775000000000 : Int) * 6146269124773276984349 = (192396061775000000000 : Int) * 6146269124773276984349 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G007082F02AtanMagnitude) = q11EdgeS002G007082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G007082F02AtanIndex_exact : atIdx q11EdgeS002G007082F02AtanReduced = q11EdgeS002G007082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G007082F02AtanReduced = N3.frac (192396061775000000000) (6146269124773276984349) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6146269124773276984349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6146269124773276984348 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (192396061775000000000 : Int) * 8 < (1 : Int) * 6146269124773276984349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4607100630573276984348 rfl
  have hBridge13 : q11EdgeS002G007082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G007082F02AtanIndex]
theorem q11EdgeS002G007082F02AtanRatio_exact : (q11EdgeS002G007082F02AtanReduced - (q11EdgeS002G007082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G007082F02AtanReduced * ((q11EdgeS002G007082F02AtanIndex : Rat) / 4)) = q11EdgeS002G007082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G007082F02AtanReduced = N3.frac (192396061775000000000) (6146269124773276984349) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G007082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G007082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G007082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G007082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6146269124773276984349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6146269124773276984349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((192396061775000000000 : Int) * 1 - (0 : Int) * 6146269124773276984349) * (6146269124773276984349 : Int) = (192396061775000000000 : Int) * 6146269124773276984349 * 1 := rfl
  have hBridge16 : (q11EdgeS002G007082F02AtanReduced - ((q11EdgeS002G007082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (192396061775000000000) (6146269124773276984349) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6146269124773276984349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (192396061775000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6146269124773276984349 * 1 := rfl
  have hBridge22 : (q11EdgeS002G007082F02AtanReduced * ((q11EdgeS002G007082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G007082F02AtanReduced * ((q11EdgeS002G007082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6146269124773276984349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6146269124773276984349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (192396061775000000000 : Int) * 1 * (6146269124773276984349 : Int) = (192396061775000000000 : Int) * 6146269124773276984349 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G007082F02AtanReduced - ((q11EdgeS002G007082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G007082F02AtanReduced * ((q11EdgeS002G007082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (192396061775000000000) (6146269124773276984349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G007082F02AtanRatio = N3.frac (192396061775000000000) (6146269124773276984349) := rfl
  have hInt35 : (6146269124773276984349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6146269124773276984349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (192396061775000000000 : Int) * 6146269124773276984349 = (192396061775000000000 : Int) * 6146269124773276984349 := rfl
  have hBridge38 : ((q11EdgeS002G007082F02AtanReduced - ((q11EdgeS002G007082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G007082F02AtanReduced * ((q11EdgeS002G007082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G007082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G007082F02AtanDown_exact : rdn q11EdgeS002G007082F02AtanRatio = q11EdgeS002G007082F02AtanDown := by
  have hBridge1 : q11EdgeS002G007082F02AtanRatio = N3.frac (192396061775000000000) (6146269124773276984349) := rfl
  have hInt2 : 0 < (6146269124773276984349 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (34417905035 : Int) * 6146269124773276984349 ≤ (192396061775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3922888709324936702785 rfl
  have hInt4 : (192396061775000000000 : Int) * 1099511627776 < ((34417905035 : Int)+1) * 6146269124773276984349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2223380415448340281563 rfl
  have hBridge5 : (rdn q11EdgeS002G007082F02AtanRatio) = N3.frac (34417905035) 1099511627776 := root129_rdn_cert (34417905035 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G007082F02AtanDown = N3.frac (34417905035) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34417905035 : Int) * 1099511627776 = (34417905035 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G007082F02AtanRatio) = q11EdgeS002G007082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G007082F02AtanUp_exact : rup q11EdgeS002G007082F02AtanRatio = q11EdgeS002G007082F02AtanUp := by
  have hBridge1 : q11EdgeS002G007082F02AtanRatio = N3.frac (192396061775000000000) (6146269124773276984349) := rfl
  have hInt2 : 0 < (6146269124773276984349 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((34417905036 : Int)-1) * 6146269124773276984349 < (192396061775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3922888709324936702784 rfl
  have hInt4 : (192396061775000000000 : Int) * 1099511627776 ≤ (34417905036 : Int) * 6146269124773276984349 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2223380415448340281564 rfl
  have hBridge5 : (rup q11EdgeS002G007082F02AtanRatio) = N3.frac (34417905036) 1099511627776 := root129_rup_cert (34417905036 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G007082F02AtanUp = N3.frac (8604476259) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34417905036 : Int) * 274877906944 = (8604476259 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G007082F02AtanRatio) = q11EdgeS002G007082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G007082F02AtanH0 : Rat := ((1788915015719856212789386266855192975691969845539295286463158177544720226763586674278014797605234376924623323596481976477593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS002G007082F02AtanH1 : Rat := ((493123119317254814023196046523628731996145724850710919031806218944955381043010006407913759354370271 : Rat) / (693 * 2 ^ 320))
def q11EdgeS002G007082F02AtanH2 : Rat := ((1223568683202180874922823887804074883165743597245221996714151584820577610893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G007082F02AtanH3 : Rat := ((144578480026849956797229518067687891701183179542799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G007082F02AtanH4 : Rat := ((13287522686077936416606911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G007082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G007082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G007082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G007082F02AtanP1 : Rat := ((1184592186998278351225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G007082F02AtanP2 : Rat := ((1403258649497364065624756722224504459000625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G007082F02AtanP3 : Rat := ((1662289232532333030698726795713565360058311369740054536244515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G007082F02AtanP4 : Rat := ((1969134837389166054826857931739640115057017577954309998890879994013663311573750390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G007082F02AtanP5 : Rat := ((2332621743517331428412908661761192755693045497343310294293876601647631595238445756248939656192824697265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G007082F02AtanP6 : Rat := ((2763205492592932753820216432821938513803273419538036825280676528331279772632581436958206777791336366287366340868037890869140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G007082F02AtanH6_exact : hsum (-q11EdgeS002G007082F02AtanDown ^ 2) 6 0 = q11EdgeS002G007082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G007082F02AtanDown = N3.frac (34417905035) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34417905035 : Int) * (34417905035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1184592186998278351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanDown) = N3.frac (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F02AtanDown ^ 2) = (q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanDown) := pow_two q11EdgeS002G007082F02AtanDown
  have hBridge8 : (q11EdgeS002G007082F02AtanDown ^ 2) = N3.frac (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082F02AtanDown ^ 2)) = N3.frac (-1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G007082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G007082F02AtanH5_exact : hsum (-q11EdgeS002G007082F02AtanDown ^ 2) 5 1 = q11EdgeS002G007082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G007082F02AtanDown = N3.frac (34417905035) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34417905035 : Int) * (34417905035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1184592186998278351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanDown) = N3.frac (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F02AtanDown ^ 2) = (q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanDown) := pow_two q11EdgeS002G007082F02AtanDown
  have hBridge8 : (q11EdgeS002G007082F02AtanDown ^ 2) = N3.frac (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082F02AtanDown ^ 2)) = N3.frac (-1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1184592186998278351225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G007082F02AtanDown ^ 2)) * q11EdgeS002G007082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G007082F02AtanDown ^ 2)) * q11EdgeS002G007082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G007082F02AtanDown ^ 2)) * q11EdgeS002G007082F02AtanH6)) = q11EdgeS002G007082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082F02AtanDown ^ 2) 5 0 q11EdgeS002G007082F02AtanH6 q11EdgeS002G007082F02AtanH5 q11EdgeS002G007082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5e0a624d255d5495 : q11EdgeS002G007082F02AtanH4 = N3.frac (13287522686077936416606911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G007082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F02AtanH4_exact : hsum (-q11EdgeS002G007082F02AtanDown ^ 2) 4 2 = q11EdgeS002G007082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G007082F02AtanDown = N3.frac (34417905035) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34417905035 : Int) * (34417905035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1184592186998278351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanDown) = N3.frac (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F02AtanDown ^ 2) = (q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanDown) := pow_two q11EdgeS002G007082F02AtanDown
  have hBridge8 : (q11EdgeS002G007082F02AtanDown ^ 2) = N3.frac (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082F02AtanDown ^ 2)) = N3.frac (-1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082F02AtanH4 = N3.frac (13287522686077936416606911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5e0a624d255d5495
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1184592186998278351225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1184592186998278351225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G007082F02AtanDown ^ 2)) * q11EdgeS002G007082F02AtanH5) = N3.frac (-1184592186998278351225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1184592186998278351225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13287522686077936416606911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G007082F02AtanDown ^ 2)) * q11EdgeS002G007082F02AtanH5)) = N3.frac (13287522686077936416606911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13287522686077936416606911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13287522686077936416606911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G007082F02AtanDown ^ 2)) * q11EdgeS002G007082F02AtanH5)) = q11EdgeS002G007082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082F02AtanDown ^ 2) 4 1 q11EdgeS002G007082F02AtanH5 q11EdgeS002G007082F02AtanH4 q11EdgeS002G007082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_89c4aef6f756e7fe : q11EdgeS002G007082F02AtanH3 = N3.frac (144578480026849956797229518067687891701183179542799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G007082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F02AtanH3_exact : hsum (-q11EdgeS002G007082F02AtanDown ^ 2) 3 3 = q11EdgeS002G007082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G007082F02AtanDown = N3.frac (34417905035) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34417905035 : Int) * (34417905035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1184592186998278351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanDown) = N3.frac (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F02AtanDown ^ 2) = (q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanDown) := pow_two q11EdgeS002G007082F02AtanDown
  have hBridge8 : (q11EdgeS002G007082F02AtanDown ^ 2) = N3.frac (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082F02AtanDown ^ 2)) = N3.frac (-1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082F02AtanH3 = N3.frac (144578480026849956797229518067687891701183179542799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_89c4aef6f756e7fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082F02AtanH4 = N3.frac (13287522686077936416606911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5e0a624d255d5495
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1184592186998278351225 : Int) * (13287522686077936416606911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-15740295558490300705040053032018177822020315975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082F02AtanDown ^ 2)) * q11EdgeS002G007082F02AtanH4) = N3.frac (-15740295558490300705040053032018177822020315975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-15740295558490300705040053032018177822020315975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144578480026849956797229518067687891701183179542799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G007082F02AtanDown ^ 2)) * q11EdgeS002G007082F02AtanH4)) = N3.frac (144578480026849956797229518067687891701183179542799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144578480026849956797229518067687891701183179542799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144578480026849956797229518067687891701183179542799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G007082F02AtanDown ^ 2)) * q11EdgeS002G007082F02AtanH4)) = q11EdgeS002G007082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082F02AtanDown ^ 2) 3 2 q11EdgeS002G007082F02AtanH4 q11EdgeS002G007082F02AtanH3 q11EdgeS002G007082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_edf7bdd7f0be4f08 : q11EdgeS002G007082F02AtanH2 = N3.frac (1223568683202180874922823887804074883165743597245221996714151584820577610893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G007082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F02AtanH2_exact : hsum (-q11EdgeS002G007082F02AtanDown ^ 2) 2 4 = q11EdgeS002G007082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G007082F02AtanDown = N3.frac (34417905035) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34417905035 : Int) * (34417905035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1184592186998278351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanDown) = N3.frac (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F02AtanDown ^ 2) = (q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanDown) := pow_two q11EdgeS002G007082F02AtanDown
  have hBridge8 : (q11EdgeS002G007082F02AtanDown ^ 2) = N3.frac (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082F02AtanDown ^ 2)) = N3.frac (-1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082F02AtanH2 = N3.frac (1223568683202180874922823887804074883165743597245221996714151584820577610893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_edf7bdd7f0be4f08
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082F02AtanH3 = N3.frac (144578480026849956797229518067687891701183179542799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_89c4aef6f756e7fe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1184592186998278351225 : Int) * (144578480026849956797229518067687891701183179542799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-171266537847893095680256042153529660540548657916388252824302535041578775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082F02AtanDown ^ 2)) * q11EdgeS002G007082F02AtanH3) = N3.frac (-171266537847893095680256042153529660540548657916388252824302535041578775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-171266537847893095680256042153529660540548657916388252824302535041578775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223568683202180874922823887804074883165743597245221996714151584820577610893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G007082F02AtanDown ^ 2)) * q11EdgeS002G007082F02AtanH3)) = N3.frac (1223568683202180874922823887804074883165743597245221996714151584820577610893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223568683202180874922823887804074883165743597245221996714151584820577610893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223568683202180874922823887804074883165743597245221996714151584820577610893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G007082F02AtanDown ^ 2)) * q11EdgeS002G007082F02AtanH3)) = q11EdgeS002G007082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082F02AtanDown ^ 2) 2 3 q11EdgeS002G007082F02AtanH3 q11EdgeS002G007082F02AtanH2 q11EdgeS002G007082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0c434fd439e0fef3 : q11EdgeS002G007082F02AtanH1 = N3.frac (493123119317254814023196046523628731996145724850710919031806218944955381043010006407913759354370271) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G007082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F02AtanH1_exact : hsum (-q11EdgeS002G007082F02AtanDown ^ 2) 1 5 = q11EdgeS002G007082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G007082F02AtanDown = N3.frac (34417905035) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34417905035 : Int) * (34417905035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1184592186998278351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanDown) = N3.frac (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F02AtanDown ^ 2) = (q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanDown) := pow_two q11EdgeS002G007082F02AtanDown
  have hBridge8 : (q11EdgeS002G007082F02AtanDown ^ 2) = N3.frac (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082F02AtanDown ^ 2)) = N3.frac (-1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082F02AtanH1 = N3.frac (493123119317254814023196046523628731996145724850710919031806218944955381043010006407913759354370271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0c434fd439e0fef3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082F02AtanH2 = N3.frac (1223568683202180874922823887804074883165743597245221996714151584820577610893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_edf7bdd7f0be4f08
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1184592186998278351225 : Int) * (1223568683202180874922823887804074883165743597245221996714151584820577610893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-289885980475415010053967601537806477079019813675870825960392461977375612317960647390482727978785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082F02AtanDown ^ 2)) * q11EdgeS002G007082F02AtanH2) = N3.frac (-289885980475415010053967601537806477079019813675870825960392461977375612317960647390482727978785) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-289885980475415010053967601537806477079019813675870825960392461977375612317960647390482727978785 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493123119317254814023196046523628731996145724850710919031806218944955381043010006407913759354370271 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G007082F02AtanDown ^ 2)) * q11EdgeS002G007082F02AtanH2)) = N3.frac (493123119317254814023196046523628731996145724850710919031806218944955381043010006407913759354370271) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493123119317254814023196046523628731996145724850710919031806218944955381043010006407913759354370271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493123119317254814023196046523628731996145724850710919031806218944955381043010006407913759354370271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G007082F02AtanDown ^ 2)) * q11EdgeS002G007082F02AtanH2)) = q11EdgeS002G007082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082F02AtanDown ^ 2) 1 4 q11EdgeS002G007082F02AtanH2 q11EdgeS002G007082F02AtanH1 q11EdgeS002G007082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_205986e9646a5202 : q11EdgeS002G007082F02AtanH0 = N3.frac (1788915015719856212789386266855192975691969845539295286463158177544720226763586674278014797605234376924623323596481976477593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G007082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F02AtanH0_exact : hsum (-q11EdgeS002G007082F02AtanDown ^ 2) 0 6 = q11EdgeS002G007082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G007082F02AtanDown = N3.frac (34417905035) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34417905035 : Int) * (34417905035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1184592186998278351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanDown) = N3.frac (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F02AtanDown ^ 2) = (q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanDown) := pow_two q11EdgeS002G007082F02AtanDown
  have hBridge8 : (q11EdgeS002G007082F02AtanDown ^ 2) = N3.frac (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082F02AtanDown ^ 2)) = N3.frac (-1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082F02AtanH0 = N3.frac (1788915015719856212789386266855192975691969845539295286463158177544720226763586674278014797605234376924623323596481976477593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_205986e9646a5202
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082F02AtanH1 = N3.frac (493123119317254814023196046523628731996145724850710919031806218944955381043010006407913759354370271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0c434fd439e0fef3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1184592186998278351225 : Int) * (493123119317254814023196046523628731996145724850710919031806218944955381043010006407913759354370271 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-584149794371439842165719342894253218516268891356607928488756537948575294084273600329432217901140260457574580632036431975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082F02AtanDown ^ 2)) * q11EdgeS002G007082F02AtanH1) = N3.frac (-584149794371439842165719342894253218516268891356607928488756537948575294084273600329432217901140260457574580632036431975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-584149794371439842165719342894253218516268891356607928488756537948575294084273600329432217901140260457574580632036431975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1788915015719856212789386266855192975691969845539295286463158177544720226763586674278014797605234376924623323596481976477593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G007082F02AtanDown ^ 2)) * q11EdgeS002G007082F02AtanH1)) = N3.frac (1788915015719856212789386266855192975691969845539295286463158177544720226763586674278014797605234376924623323596481976477593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1788915015719856212789386266855192975691969845539295286463158177544720226763586674278014797605234376924623323596481976477593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1788915015719856212789386266855192975691969845539295286463158177544720226763586674278014797605234376924623323596481976477593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G007082F02AtanDown ^ 2)) * q11EdgeS002G007082F02AtanH1)) = q11EdgeS002G007082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082F02AtanDown ^ 2) 0 5 q11EdgeS002G007082F02AtanH1 q11EdgeS002G007082F02AtanH0 q11EdgeS002G007082F02AtanH1_exact hBridge33
theorem q11EdgeS002G007082F02AtanP0_exact : (q11EdgeS002G007082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G007082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G007082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G007082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_70da5db3b9362740 : q11EdgeS002G007082F02AtanP1 = N3.frac (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G007082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F02AtanP1_exact : (q11EdgeS002G007082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G007082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G007082F02AtanP1 = N3.frac (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_70da5db3b9362740
  have hBridge2 : q11EdgeS002G007082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G007082F02AtanDown = N3.frac (34417905035) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34417905035 : Int) * (34417905035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1184592186998278351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanDown) = N3.frac (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F02AtanDown ^ 2) = (q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanDown) := pow_two q11EdgeS002G007082F02AtanDown
  have hBridge10 : (q11EdgeS002G007082F02AtanDown ^ 2) = N3.frac (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1184592186998278351225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1184592186998278351225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F02AtanP0 * (q11EdgeS002G007082F02AtanDown ^ 2)) = N3.frac (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1184592186998278351225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1184592186998278351225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082F02AtanP0 * (q11EdgeS002G007082F02AtanDown ^ 2)) = q11EdgeS002G007082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F02AtanDown ^ 2) 0 q11EdgeS002G007082F02AtanP0 q11EdgeS002G007082F02AtanP1 q11EdgeS002G007082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3b68970d6283a104 : q11EdgeS002G007082F02AtanP2 = N3.frac (1403258649497364065624756722224504459000625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G007082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F02AtanP2_exact : (q11EdgeS002G007082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G007082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G007082F02AtanP2 = N3.frac (1403258649497364065624756722224504459000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3b68970d6283a104
  have hBridge2 : q11EdgeS002G007082F02AtanP1 = N3.frac (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_70da5db3b9362740
  have hBridge3 : q11EdgeS002G007082F02AtanDown = N3.frac (34417905035) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34417905035 : Int) * (34417905035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1184592186998278351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanDown) = N3.frac (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F02AtanDown ^ 2) = (q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanDown) := pow_two q11EdgeS002G007082F02AtanDown
  have hBridge10 : (q11EdgeS002G007082F02AtanDown ^ 2) = N3.frac (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1184592186998278351225 : Int) * (1184592186998278351225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1403258649497364065624756722224504459000625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F02AtanP1 * (q11EdgeS002G007082F02AtanDown ^ 2)) = N3.frac (1403258649497364065624756722224504459000625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1403258649497364065624756722224504459000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1403258649497364065624756722224504459000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082F02AtanP1 * (q11EdgeS002G007082F02AtanDown ^ 2)) = q11EdgeS002G007082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F02AtanDown ^ 2) 1 q11EdgeS002G007082F02AtanP1 q11EdgeS002G007082F02AtanP2 q11EdgeS002G007082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f6241eb4365bc0a2 : q11EdgeS002G007082F02AtanP3 = N3.frac (1662289232532333030698726795713565360058311369740054536244515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G007082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F02AtanP3_exact : (q11EdgeS002G007082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G007082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G007082F02AtanP3 = N3.frac (1662289232532333030698726795713565360058311369740054536244515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f6241eb4365bc0a2
  have hBridge2 : q11EdgeS002G007082F02AtanP2 = N3.frac (1403258649497364065624756722224504459000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3b68970d6283a104
  have hBridge3 : q11EdgeS002G007082F02AtanDown = N3.frac (34417905035) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34417905035 : Int) * (34417905035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1184592186998278351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanDown) = N3.frac (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F02AtanDown ^ 2) = (q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanDown) := pow_two q11EdgeS002G007082F02AtanDown
  have hBridge10 : (q11EdgeS002G007082F02AtanDown ^ 2) = N3.frac (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1403258649497364065624756722224504459000625 : Int) * (1184592186998278351225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1662289232532333030698726795713565360058311369740054536244515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F02AtanP2 * (q11EdgeS002G007082F02AtanDown ^ 2)) = N3.frac (1662289232532333030698726795713565360058311369740054536244515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1662289232532333030698726795713565360058311369740054536244515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1662289232532333030698726795713565360058311369740054536244515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082F02AtanP2 * (q11EdgeS002G007082F02AtanDown ^ 2)) = q11EdgeS002G007082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F02AtanDown ^ 2) 2 q11EdgeS002G007082F02AtanP2 q11EdgeS002G007082F02AtanP3 q11EdgeS002G007082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cf7a09c232b70e94 : q11EdgeS002G007082F02AtanP4 = N3.frac (1969134837389166054826857931739640115057017577954309998890879994013663311573750390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G007082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F02AtanP4_exact : (q11EdgeS002G007082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G007082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G007082F02AtanP4 = N3.frac (1969134837389166054826857931739640115057017577954309998890879994013663311573750390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cf7a09c232b70e94
  have hBridge2 : q11EdgeS002G007082F02AtanP3 = N3.frac (1662289232532333030698726795713565360058311369740054536244515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f6241eb4365bc0a2
  have hBridge3 : q11EdgeS002G007082F02AtanDown = N3.frac (34417905035) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34417905035 : Int) * (34417905035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1184592186998278351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanDown) = N3.frac (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F02AtanDown ^ 2) = (q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanDown) := pow_two q11EdgeS002G007082F02AtanDown
  have hBridge10 : (q11EdgeS002G007082F02AtanDown ^ 2) = N3.frac (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1662289232532333030698726795713565360058311369740054536244515625 : Int) * (1184592186998278351225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1969134837389166054826857931739640115057017577954309998890879994013663311573750390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F02AtanP3 * (q11EdgeS002G007082F02AtanDown ^ 2)) = N3.frac (1969134837389166054826857931739640115057017577954309998890879994013663311573750390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1969134837389166054826857931739640115057017577954309998890879994013663311573750390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1969134837389166054826857931739640115057017577954309998890879994013663311573750390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082F02AtanP3 * (q11EdgeS002G007082F02AtanDown ^ 2)) = q11EdgeS002G007082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F02AtanDown ^ 2) 3 q11EdgeS002G007082F02AtanP3 q11EdgeS002G007082F02AtanP4 q11EdgeS002G007082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_452920b0eb65adc2 : q11EdgeS002G007082F02AtanP5 = N3.frac (2332621743517331428412908661761192755693045497343310294293876601647631595238445756248939656192824697265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G007082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F02AtanP5_exact : (q11EdgeS002G007082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G007082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G007082F02AtanP5 = N3.frac (2332621743517331428412908661761192755693045497343310294293876601647631595238445756248939656192824697265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_452920b0eb65adc2
  have hBridge2 : q11EdgeS002G007082F02AtanP4 = N3.frac (1969134837389166054826857931739640115057017577954309998890879994013663311573750390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cf7a09c232b70e94
  have hBridge3 : q11EdgeS002G007082F02AtanDown = N3.frac (34417905035) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34417905035 : Int) * (34417905035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1184592186998278351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanDown) = N3.frac (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F02AtanDown ^ 2) = (q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanDown) := pow_two q11EdgeS002G007082F02AtanDown
  have hBridge10 : (q11EdgeS002G007082F02AtanDown ^ 2) = N3.frac (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1969134837389166054826857931739640115057017577954309998890879994013663311573750390625 : Int) * (1184592186998278351225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2332621743517331428412908661761192755693045497343310294293876601647631595238445756248939656192824697265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F02AtanP4 * (q11EdgeS002G007082F02AtanDown ^ 2)) = N3.frac (2332621743517331428412908661761192755693045497343310294293876601647631595238445756248939656192824697265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2332621743517331428412908661761192755693045497343310294293876601647631595238445756248939656192824697265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2332621743517331428412908661761192755693045497343310294293876601647631595238445756248939656192824697265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082F02AtanP4 * (q11EdgeS002G007082F02AtanDown ^ 2)) = q11EdgeS002G007082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F02AtanDown ^ 2) 4 q11EdgeS002G007082F02AtanP4 q11EdgeS002G007082F02AtanP5 q11EdgeS002G007082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_917be565400bf4a8 : q11EdgeS002G007082F02AtanP6 = N3.frac (2763205492592932753820216432821938513803273419538036825280676528331279772632581436958206777791336366287366340868037890869140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G007082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F02AtanP6_exact : (q11EdgeS002G007082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G007082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G007082F02AtanP6 = N3.frac (2763205492592932753820216432821938513803273419538036825280676528331279772632581436958206777791336366287366340868037890869140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_917be565400bf4a8
  have hBridge2 : q11EdgeS002G007082F02AtanP5 = N3.frac (2332621743517331428412908661761192755693045497343310294293876601647631595238445756248939656192824697265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_452920b0eb65adc2
  have hBridge3 : q11EdgeS002G007082F02AtanDown = N3.frac (34417905035) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34417905035 : Int) * (34417905035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1184592186998278351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanDown) = N3.frac (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F02AtanDown ^ 2) = (q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanDown) := pow_two q11EdgeS002G007082F02AtanDown
  have hBridge10 : (q11EdgeS002G007082F02AtanDown ^ 2) = N3.frac (1184592186998278351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2332621743517331428412908661761192755693045497343310294293876601647631595238445756248939656192824697265625 : Int) * (1184592186998278351225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2763205492592932753820216432821938513803273419538036825280676528331279772632581436958206777791336366287366340868037890869140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F02AtanP5 * (q11EdgeS002G007082F02AtanDown ^ 2)) = N3.frac (2763205492592932753820216432821938513803273419538036825280676528331279772632581436958206777791336366287366340868037890869140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2763205492592932753820216432821938513803273419538036825280676528331279772632581436958206777791336366287366340868037890869140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2763205492592932753820216432821938513803273419538036825280676528331279772632581436958206777791336366287366340868037890869140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082F02AtanP5 * (q11EdgeS002G007082F02AtanDown ^ 2)) = q11EdgeS002G007082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F02AtanDown ^ 2) 5 q11EdgeS002G007082F02AtanP5 q11EdgeS002G007082F02AtanP6 q11EdgeS002G007082F02AtanP5_exact hBridge19
def q11EdgeS002G007082F02AtanSeries : QI := ⟨((967647428506670868763615638491231148621863009683216443510459965398240366274008722336791853668526066422402230413929728128707875328762333726719219669911593573065 : Rat) / (9009 * 2 ^ 520)), ((967647428534794701585226202015195940295381231241850108627837170795289124244934388125925153429185531768867350178803578022640710227416097225889992873864379737399 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G007082F02AtanShifted : QI := ⟨((967647428506670868763615638491231148621863009683216443510459965398240366274008722336791853668526066422402230413929728128707875328762333726719219669911593573065 : Rat) / (9009 * 2 ^ 520)), ((967647428534794701585226202015195940295381231241850108627837170795289124244934388125925153429185531768867350178803578022640710227416097225889992873864379737399 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G007082F02AtanPositive : QI := ⟨((4539992545699080787286896219429967895932301774345504525766338473429760292614729027943183710765984404294597618943810084784122496550788115131502961801398459205913418425188968057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4539992545701762885005728518550323163359669755522447765345856606778656925195868827924171230612779789062167682465354680512844972658573186611711535445910292804489267820195780999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G007082F02AtanValue : QI := ⟨((211587769531 : Rat) / 137438953472), ((846351078125 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ce799a0d79204a91 : q11EdgeS002G007082F02AtanSeries.lo = N3.frac (967647428506670868763615638491231148621863009683216443510459965398240366274008722336791853668526066422402230413929728128707875328762333726719219669911593573065) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a6c2c33edc169bbc : q11EdgeS002G007082F02AtanSeries.hi = N3.frac (967647428534794701585226202015195940295381231241850108627837170795289124244934388125925153429185531768867350178803578022640710227416097225889992873864379737399) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F02AtanSeries_exact : atser q11EdgeS002G007082F02AtanRatio = q11EdgeS002G007082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G007082F02AtanRatio q11EdgeS002G007082F02AtanDown q11EdgeS002G007082F02AtanUp q11EdgeS002G007082F02AtanH0 q11EdgeS002G007082F02AtanP6 q11EdgeS002G007082F02AtanSeries
    q11EdgeS002G007082F02AtanDown_exact q11EdgeS002G007082F02AtanUp_exact q11EdgeS002G007082F02AtanH0_exact q11EdgeS002G007082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082F02AtanDown = N3.frac (34417905035) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G007082F02AtanUp = N3.frac (8604476259) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G007082F02AtanH0 = N3.frac (1788915015719856212789386266855192975691969845539295286463158177544720226763586674278014797605234376924623323596481976477593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_205986e9646a5202
  have hBridge7 : q11EdgeS002G007082F02AtanP6 = N3.frac (2763205492592932753820216432821938513803273419538036825280676528331279772632581436958206777791336366287366340868037890869140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_917be565400bf4a8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (34417905035 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34417905035 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G007082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (34417905035 : Int) * (1788915015719856212789386266855192975691969845539295286463158177544720226763586674278014797605234376924623323596481976477593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (61570707126731543295639848988555199933965281555855083530312099180917850230392791551292190492301702203909080904689791326494899679380755 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanH0) = N3.frac (61570707126731543295639848988555199933965281555855083530312099180917850230392791551292190492301702203909080904689791326494899679380755) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (34417905035 : Int) * (2763205492592932753820216432821938513803273419538036825280676528331279772632581436958206777791336366287366340868037890869140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (95103744236253955433125242648011936832690101225799865022843211972659474234484579844131400141915562100620550240251567594715775643310546875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanP6) = N3.frac (95103744236253955433125242648011936832690101225799865022843211972659474234484579844131400141915562100620550240251567594715775643310546875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (95103744236253955433125242648011936832690101225799865022843211972659474234484579844131400141915562100620550240251567594715775643310546875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (95103744236253955433125242648011936832690101225799865022843211972659474234484579844131400141915562100620550240251567594715775643310546875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanP6) / (13 : Rat)) = N3.frac (95103744236253955433125242648011936832690101225799865022843211972659474234484579844131400141915562100620550240251567594715775643310546875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((61570707126731543295639848988555199933965281555855083530312099180917850230392791551292190492301702203909080904689791326494899679380755 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (95103744236253955433125242648011936832690101225799865022843211972659474234484579844131400141915562100620550240251567594715775643310546875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (967647428506670868763615638491231148621863009683216443510459965398240366274008722336791853668526066422402230413929728128707875328762333726719219669911593573065 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanH0) - ((q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanP6) / (13 : Rat))) = N3.frac (967647428506670868763615638491231148621863009683216443510459965398240366274008722336791853668526066422402230413929728128707875328762333726719219669911593573065) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((61570707126731543295639848988555199933965281555855083530312099180917850230392791551292190492301702203909080904689791326494899679380755 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (95103744236253955433125242648011936832690101225799865022843211972659474234484579844131400141915562100620550240251567594715775643310546875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (967647428506670868895429428002679130852174595993360987960568445697198979195669414130897884957521694086368351010624697200167957961751006412995284711540011541815 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanH0) + ((q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanP6) / (13 : Rat))) = N3.frac (967647428506670868895429428002679130852174595993360987960568445697198979195669414130897884957521694086368351010624697200167957961751006412995284711540011541815) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8604476259 : Int) * 1099511627776 - (34417905035 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G007082F02AtanUp - q11EdgeS002G007082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((967647428506670868895429428002679130852174595993360987960568445697198979195669414130897884957521694086368351010624697200167957961751006412995284711540011541815 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (967647428534794701585226202015195940295381231241850108627837170795289124244934388125925153429185531768867350178803578022640710227416097225889992873864379737399 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanH0) + ((q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G007082F02AtanUp - q11EdgeS002G007082F02AtanDown)) = N3.frac (967647428534794701585226202015195940295381231241850108627837170795289124244934388125925153429185531768867350178803578022640710227416097225889992873864379737399) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G007082F02AtanSeries.lo = N3.frac (967647428506670868763615638491231148621863009683216443510459965398240366274008722336791853668526066422402230413929728128707875328762333726719219669911593573065) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce799a0d79204a91
  have hBridge52 : q11EdgeS002G007082F02AtanSeries.hi = N3.frac (967647428534794701585226202015195940295381231241850108627837170795289124244934388125925153429185531768867350178803578022640710227416097225889992873864379737399) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6c2c33edc169bbc
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (967647428506670868763615638491231148621863009683216443510459965398240366274008722336791853668526066422402230413929728128707875328762333726719219669911593573065 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (967647428506670868763615638491231148621863009683216443510459965398240366274008722336791853668526066422402230413929728128707875328762333726719219669911593573065 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanH0) - ((q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanP6) / (13 : Rat))) = q11EdgeS002G007082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (967647428534794701585226202015195940295381231241850108627837170795289124244934388125925153429185531768867350178803578022640710227416097225889992873864379737399 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (967647428534794701585226202015195940295381231241850108627837170795289124244934388125925153429185531768867350178803578022640710227416097225889992873864379737399 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanH0) + ((q11EdgeS002G007082F02AtanDown * q11EdgeS002G007082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G007082F02AtanUp - q11EdgeS002G007082F02AtanDown)) = q11EdgeS002G007082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_61201ba7202a6435 : q11EdgeS002G007082F02AtanShifted.lo = N3.frac (967647428506670868763615638491231148621863009683216443510459965398240366274008722336791853668526066422402230413929728128707875328762333726719219669911593573065) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_61d33870f7126669 : q11EdgeS002G007082F02AtanShifted.hi = N3.frac (967647428534794701585226202015195940295381231241850108627837170795289124244934388125925153429185531768867350178803578022640710227416097225889992873864379737399) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F02AtanShifted_exact : atanS q11EdgeS002G007082F02AtanReduced = q11EdgeS002G007082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G007082F02AtanReduced q11EdgeS002G007082F02AtanRatio q11EdgeS002G007082F02AtanIndex q11EdgeS002G007082F02AtanSeries q11EdgeS002G007082F02AtanShifted
    q11EdgeS002G007082F02AtanIndex_exact q11EdgeS002G007082F02AtanRatio_exact q11EdgeS002G007082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082F02AtanSeries.lo = N3.frac (967647428506670868763615638491231148621863009683216443510459965398240366274008722336791853668526066422402230413929728128707875328762333726719219669911593573065) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce799a0d79204a91
  have hBridge5 : q11EdgeS002G007082F02AtanSeries.hi = N3.frac (967647428534794701585226202015195940295381231241850108627837170795289124244934388125925153429185531768867350178803578022640710227416097225889992873864379737399) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6c2c33edc169bbc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (967647428506670868763615638491231148621863009683216443510459965398240366274008722336791853668526066422402230413929728128707875328762333726719219669911593573065 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (967647428506670868763615638491231148621863009683216443510459965398240366274008722336791853668526066422402230413929728128707875328762333726719219669911593573065 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G007082F02AtanSeries.lo) = N3.frac (967647428506670868763615638491231148621863009683216443510459965398240366274008722336791853668526066422402230413929728128707875328762333726719219669911593573065) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (967647428534794701585226202015195940295381231241850108627837170795289124244934388125925153429185531768867350178803578022640710227416097225889992873864379737399 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (967647428534794701585226202015195940295381231241850108627837170795289124244934388125925153429185531768867350178803578022640710227416097225889992873864379737399 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G007082F02AtanSeries.hi) = N3.frac (967647428534794701585226202015195940295381231241850108627837170795289124244934388125925153429185531768867350178803578022640710227416097225889992873864379737399) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G007082F02AtanShifted.lo = N3.frac (967647428506670868763615638491231148621863009683216443510459965398240366274008722336791853668526066422402230413929728128707875328762333726719219669911593573065) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61201ba7202a6435
  have hBridge17 : q11EdgeS002G007082F02AtanShifted.hi = N3.frac (967647428534794701585226202015195940295381231241850108627837170795289124244934388125925153429185531768867350178803578022640710227416097225889992873864379737399) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61d33870f7126669
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (967647428506670868763615638491231148621863009683216443510459965398240366274008722336791853668526066422402230413929728128707875328762333726719219669911593573065 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (967647428506670868763615638491231148621863009683216443510459965398240366274008722336791853668526066422402230413929728128707875328762333726719219669911593573065 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G007082F02AtanSeries.lo) = q11EdgeS002G007082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (967647428534794701585226202015195940295381231241850108627837170795289124244934388125925153429185531768867350178803578022640710227416097225889992873864379737399 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (967647428534794701585226202015195940295381231241850108627837170795289124244934388125925153429185531768867350178803578022640710227416097225889992873864379737399 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G007082F02AtanSeries.hi) = q11EdgeS002G007082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G007082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c898f71477ef5e8d : q11EdgeS002G007082F02AtanPositive.lo = N3.frac (4539992545699080787286896219429967895932301774345504525766338473429760292614729027943183710765984404294597618943810084784122496550788115131502961801398459205913418425188968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d2b7f010ec8e4870 : q11EdgeS002G007082F02AtanPositive.hi = N3.frac (4539992545701762885005728518550323163359669755522447765345856606778656925195868827924171230612779789062167682465354680512844972658573186611711535445910292804489267820195780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F02AtanPositive_exact : atanP q11EdgeS002G007082F02AtanMagnitude = q11EdgeS002G007082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G007082F02AtanMagnitude q11EdgeS002G007082F02AtanReduced q11EdgeS002G007082F02AtanShifted q11EdgeS002G007082F02AtanPositive
    q11EdgeS002G007082F02AtanReduced_exact q11EdgeS002G007082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082F02AtanMagnitude = N3.frac (6146269124773276984349) (192396061775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt7 : (1 : Int) * 192396061775000000000 < (6146269124773276984349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5953873062998276984348 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G007082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G007082F02AtanShifted.lo = N3.frac (967647428506670868763615638491231148621863009683216443510459965398240366274008722336791853668526066422402230413929728128707875328762333726719219669911593573065) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61201ba7202a6435
  have hBridge24 : q11EdgeS002G007082F02AtanShifted.hi = N3.frac (967647428534794701585226202015195940295381231241850108627837170795289124244934388125925153429185531768867350178803578022640710227416097225889992873864379737399) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61d33870f7126669
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (967647428534794701585226202015195940295381231241850108627837170795289124244934388125925153429185531768867350178803578022640710227416097225889992873864379737399 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4539992545699080787286896219429967895932301774345504525766338473429760292614729027943183710765984404294597618943810084784122496550788115131502961801398459205913418425188968057 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G007082F02AtanShifted.hi) = N3.frac (4539992545699080787286896219429967895932301774345504525766338473429760292614729027943183710765984404294597618943810084784122496550788115131502961801398459205913418425188968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (967647428506670868763615638491231148621863009683216443510459965398240366274008722336791853668526066422402230413929728128707875328762333726719219669911593573065 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4539992545701762885005728518550323163359669755522447765345856606778656925195868827924171230612779789062167682465354680512844972658573186611711535445910292804489267820195780999 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G007082F02AtanShifted.lo) = N3.frac (4539992545701762885005728518550323163359669755522447765345856606778656925195868827924171230612779789062167682465354680512844972658573186611711535445910292804489267820195780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G007082F02AtanPositive.lo = N3.frac (4539992545699080787286896219429967895932301774345504525766338473429760292614729027943183710765984404294597618943810084784122496550788115131502961801398459205913418425188968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c898f71477ef5e8d
  have hBridge46 : q11EdgeS002G007082F02AtanPositive.hi = N3.frac (4539992545701762885005728518550323163359669755522447765345856606778656925195868827924171230612779789062167682465354680512844972658573186611711535445910292804489267820195780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2b7f010ec8e4870
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4539992545699080787286896219429967895932301774345504525766338473429760292614729027943183710765984404294597618943810084784122496550788115131502961801398459205913418425188968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4539992545699080787286896219429967895932301774345504525766338473429760292614729027943183710765984404294597618943810084784122496550788115131502961801398459205913418425188968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G007082F02AtanShifted.hi) = q11EdgeS002G007082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4539992545701762885005728518550323163359669755522447765345856606778656925195868827924171230612779789062167682465354680512844972658573186611711535445910292804489267820195780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4539992545701762885005728518550323163359669755522447765345856606778656925195868827924171230612779789062167682465354680512844972658573186611711535445910292804489267820195780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G007082F02AtanShifted.lo) = q11EdgeS002G007082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G007082F02AtanValue_exact : atanI q11EdgeS002G007082F02AtanArgument = q11EdgeS002G007082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G007082F02AtanArgument q11EdgeS002G007082F02AtanMagnitude q11EdgeS002G007082F02AtanPositive q11EdgeS002G007082F02AtanValue
    q11EdgeS002G007082F02AtanMagnitude_exact q11EdgeS002G007082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082F02AtanArgument = N3.frac (6146269124773276984349) (192396061775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt7 : (0 : Int) * 192396061775000000000 ≤ (6146269124773276984349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6146269124773276984349 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G007082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G007082F02AtanPositive.lo = N3.frac (4539992545699080787286896219429967895932301774345504525766338473429760292614729027943183710765984404294597618943810084784122496550788115131502961801398459205913418425188968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c898f71477ef5e8d
  have hBridge10 : q11EdgeS002G007082F02AtanPositive.hi = N3.frac (4539992545701762885005728518550323163359669755522447765345856606778656925195868827924171230612779789062167682465354680512844972658573186611711535445910292804489267820195780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2b7f010ec8e4870
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1692702156248 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4539992545699080787286896219429967895932301774345504525766338473429760292614729027943183710765984404294597618943810084784122496550788115131502961801398459205913418425188968057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1321654152055553103105137984166094774561512432179345314906333983907971648984448355930999053119124746136723579997651428943788209986848054766166710069932734400112748749737951232 rfl
  have hInt13 : (4539992545699080787286896219429967895932301774345504525766338473429760292614729027943183710765984404294597618943810084784122496550788115131502961801398459205913418425188968057 : Int) * 1099511627776 < ((1692702156248 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1627343446598081107589744613705889301670460387100851753939163209609835288196522950563338973057282309040510233732867439028415616435340095835576960435336103999887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G007082F02AtanPositive.lo) = N3.frac (1692702156248) 1099511627776 := root129_rdn_cert (1692702156248 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1692702156250 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4539992545701762885005728518550323163359669755522447765345856606778656925195868827924171230612779789062167682465354680512844972658573186611711535445910292804489267820195780999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1321654182089516468196608410775271533533329242933880834215203413244182586318118848127760669937913649660707061730639183199617152721302480032801968429243819705878453218101428223 rfl
  have hInt17 : (4539992545701762885005728518550323163359669755522447765345856606778656925195868827924171230612779789062167682465354680512844972658573186611711535445910292804489267820195780999 : Int) * 1099511627776 ≤ (1692702156250 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1627343416564117742498274187096712542698643576346316234630293780273624350862852458366577356238493405516526751999879684772586673700885670568941702076025018694121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G007082F02AtanPositive.hi) = N3.frac (1692702156250) 1099511627776 := root129_rup_cert (1692702156250 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G007082F02AtanValue.lo = N3.frac (211587769531) (137438953472) := rfl
  have hBridge20 : q11EdgeS002G007082F02AtanValue.hi = N3.frac (846351078125) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1692702156248 : Int) * 137438953472 = (211587769531 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G007082F02AtanPositive.lo) = q11EdgeS002G007082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1692702156250 : Int) * 549755813888 = (846351078125 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G007082F02AtanPositive.hi) = q11EdgeS002G007082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G007082F02 : EV := ⟨⟨((3427662430255 : Rat) / 1099511627776), ((1713831215189 : Rat) / 549755813888)⟩, ⟨((1746776570545 : Rat) / 1099511627776), ((873388285285 : Rat) / 549755813888)⟩, ⟨((211587769531 : Rat) / 137438953472), ((846351078125 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G007082F02AtU_exact : edge q11EdgeS002G007082F02U q11EdgeS002G007082Y = q11EdgeS002G007082F02 := by
  refine q11Edge082_exact q11EdgeS002G007082F02U q11EdgeS002G007082Y q11EdgeS002G007082F02LogArgument q11EdgeS002G007082F02AtanArgument q11EdgeS002G007082F02LogValue q11EdgeS002G007082F02AtanValue q11EdgeS002G007082F02
    q11EdgeS002G007082F02LogArgument_exact q11EdgeS002G007082F02AtanArgument_exact q11EdgeS002G007082F02LogValue_exact q11EdgeS002G007082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082F02U = N3.frac (6146269124773276984349) (1255646916662387005000) := rfl
  have hBridge5 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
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
  have hInt17 : 0 < (1255646916662387005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1255646916662387004999 rfl
  have hInt18 : (0 : Int) * 1255646916662387005000 ≤ (6146269124773276984349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6146269124773276984349 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G007082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251129383332477401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251129383332477400 rfl
  have hInt22 : (0 : Int) * 251129383332477401 ≤ (38479212355000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38479212355000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G007082F02LogValue.lo = N3.frac (1746776570545) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G007082F02LogValue.hi = N3.frac (873388285285) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1746776570545 : Int) * (1099511627776 : Int) = (1746776570545 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F02LogValue.lo) = N3.frac (1746776570545) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (873388285285 : Int) * (549755813888 : Int) = (873388285285 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F02LogValue.hi) = N3.frac (873388285285) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G007082F02AtanValue.lo = N3.frac (211587769531) (137438953472) := rfl
  have hBridge37 : q11EdgeS002G007082F02AtanValue.hi = N3.frac (846351078125) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1746776570545 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (647264942769 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F02LogValue.lo) - (1 : Rat)) = N3.frac (647264942769) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1380598385251376552901219450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6146269124773276984349 : Int) * (647264942769 : Int) * (1380598385251376552901219450880000 : Int) = (3978264533289246847375240393722381 : Int) * 1255646916662387005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F02LogValue.lo) - (1 : Rat))) = N3.frac (3978264533289246847375240393722381) (1380598385251376552901219450880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (539296244238818965977038848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38479212355000000 : Int) * (211587769531 : Int) * (539296244238818965977038848 : Int) = (127214542429752308679765625 : Int) * 251129383332477401 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS002G007082Y * q11EdgeS002G007082F02AtanValue.lo) = N3.frac (127214542429752308679765625) (539296244238818965977038848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1380598385251376552901219450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (539296244238818965977038848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1380598385251376552901219450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3978264533289246847375240393722381 : Int) * 539296244238818965977038848 + (127214542429752308679765625 : Int) * 1380598385251376552901219450880000) * (1380598385251376552901219450880000 : Int) = (4303933761909412757595440393722381 : Int) * 1380598385251376552901219450880000 * 539296244238818965977038848 := rfl
  have hBridge57 : ((q11EdgeS002G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082F02AtanValue.lo)) = N3.frac (4303933761909412757595440393722381) (1380598385251376552901219450880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((873388285285 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (323632471397 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F02LogValue.hi) - (1 : Rat)) = N3.frac (323632471397) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (690299192625688276450609725440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6146269124773276984349 : Int) * (323632471397 : Int) * (690299192625688276450609725440000 : Int) = (1989132266721451787747286159165553 : Int) * 1255646916662387005000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F02LogValue.hi) - (1 : Rat))) = N3.frac (1989132266721451787747286159165553) (690299192625688276450609725440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2157184976955275863908155392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (38479212355000000 : Int) * (846351078125 : Int) * (2157184976955275863908155392 : Int) = (508858169719610472412109375 : Int) * 251129383332477401 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G007082Y * q11EdgeS002G007082F02AtanValue.hi) = N3.frac (508858169719610472412109375) (2157184976955275863908155392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (690299192625688276450609725440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2157184976955275863908155392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (690299192625688276450609725440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1989132266721451787747286159165553 : Int) * 2157184976955275863908155392 + (508858169719610472412109375 : Int) * 690299192625688276450609725440000) * (690299192625688276450609725440000 : Int) = (2151966881031727138919161159165553 : Int) * 690299192625688276450609725440000 * 2157184976955275863908155392 := rfl
  have hBridge77 : ((q11EdgeS002G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082F02AtanValue.hi)) = N3.frac (2151966881031727138919161159165553) (690299192625688276450609725440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1380598385251376552901219450880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3427662430255 : Int) * 1380598385251376552901219450880000 ≤ (4303933761909412757595440393722381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239542558505141020860066778054656 rfl
  have hInt80 : (4303933761909412757595440393722381 : Int) * 1099511627776 < ((3427662430255 : Int)+1) * 1380598385251376552901219450880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1141055826746235532041152672825343 rfl
  have hBridge81 : (rdn ((q11EdgeS002G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082F02AtanValue.lo))) = N3.frac (3427662430255) 1099511627776 := root129_rdn_cert (3427662430255 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (690299192625688276450609725440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3427662430378 : Int)-1) * 690299192625688276450609725440000 < (2151966881031727138919161159165553 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 588491112588980685409115206320127 rfl
  have hInt84 : (2151966881031727138919161159165553 : Int) * 1099511627776 ≤ (3427662430378 : Int) * 690299192625688276450609725440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101808080036707591041494519119872 rfl
  have hBridge85 : (rup ((q11EdgeS002G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082F02AtanValue.hi))) = N3.frac (3427662430378) 1099511627776 := root129_rup_cert (3427662430378 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G007082F02.g.lo = N3.frac (3427662430255) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3427662430255 : Int) * 1099511627776 = (3427662430255 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082F02AtanValue.lo))) = q11EdgeS002G007082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G007082F02.g.hi = N3.frac (1713831215189) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3427662430378 : Int) * 549755813888 = (1713831215189 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082F02AtanValue.hi))) = q11EdgeS002G007082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G007082F02.l.lo = N3.frac (1746776570545) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1746776570545 : Int) * 1099511627776 = (1746776570545 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F02LogValue.lo) = q11EdgeS002G007082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G007082F02.l.hi = N3.frac (873388285285) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (873388285285 : Int) * 549755813888 = (873388285285 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F02LogValue.hi) = q11EdgeS002G007082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G007082F02.a.lo = N3.frac (211587769531) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (211587769531 : Int) * 137438953472 = (211587769531 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS002G007082F02AtanValue.lo = q11EdgeS002G007082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G007082F02.a.hi = N3.frac (846351078125) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (846351078125 : Int) * 549755813888 = (846351078125 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G007082F02AtanValue.hi = q11EdgeS002G007082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G007082F02_exact : edge (q11EdgeS002G007082X + frequencyEdge 2) q11EdgeS002G007082Y = q11EdgeS002G007082F02 := by
  rw [q11EdgeS002G007082F02U_exact]
  exact q11EdgeS002G007082F02AtU_exact

end Li2Lean.P0.Q11Data
end
