/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G020.Coordinates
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
def q11EdgeS001G020082F02U : Rat := ((24557334669388397425741 : Rat) / 5010781627963400045000)
def q11EdgeS001G020082F02LogArgument : Rat := ((603345385740359681578072977189780235609399081 : Rat) / 25107932523135541619802086076706002025000000)
def q11EdgeS001G020082F02AtanArgument : Rat := ((24557334669388397425741 : Rat) / 531695096850000000000)
theorem q11EdgeS001G020082F02U_exact : q11EdgeS001G020082X + frequencyEdge 2 = q11EdgeS001G020082F02U := by
  have hBridge1 : q11EdgeS001G020082X = N3.frac (12030380599479897313241) (5010781627963400045000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030380599479897313241 : Int) * 2 + (5 : Int) * 5010781627963400045000) * (5010781627963400045000 : Int) = (24557334669388397425741 : Int) * 5010781627963400045000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G020082X + frequencyEdge 2) = N3.frac (24557334669388397425741) (5010781627963400045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G020082F02U = N3.frac (24557334669388397425741) (5010781627963400045000) := rfl
  have hInt9 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24557334669388397425741 : Int) * 5010781627963400045000 = (24557334669388397425741 : Int) * 5010781627963400045000 := rfl
  have hBridge12 : (q11EdgeS001G020082X + frequencyEdge 2) = q11EdgeS001G020082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G020082F02LogArgument_exact : q11EdgeS001G020082F02U ^ 2 + q11EdgeS001G020082Y ^ 2 = q11EdgeS001G020082F02LogArgument := by
  have hBridge1 : q11EdgeS001G020082F02U = N3.frac (24557334669388397425741) (5010781627963400045000) := rfl
  have hInt2 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24557334669388397425741 : Int) * (24557334669388397425741 : Int) * (25107932523135541619802086076706002025000000 : Int) = (603062686064345350698150477189780235609399081 : Int) * 5010781627963400045000 * 5010781627963400045000 := rfl
  have hBridge6 : (q11EdgeS001G020082F02U * q11EdgeS001G020082F02U) = N3.frac (603062686064345350698150477189780235609399081) (25107932523135541619802086076706002025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F02U ^ 2) = (q11EdgeS001G020082F02U * q11EdgeS001G020082F02U) := pow_two q11EdgeS001G020082F02U
  have hBridge8 : (q11EdgeS001G020082F02U ^ 2) = N3.frac (603062686064345350698150477189780235609399081) (25107932523135541619802086076706002025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
  have hInt10 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1004317300925421664792083443068240081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (106339019370000000 : Int) * (106339019370000000 : Int) * (1004317300925421664792083443068240081 : Int) = (11307987040573235196900000000000000 : Int) * 1002156325592680009 * 1002156325592680009 := rfl
  have hBridge14 : (q11EdgeS001G020082Y * q11EdgeS001G020082Y) = N3.frac (11307987040573235196900000000000000) (1004317300925421664792083443068240081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G020082Y ^ 2) = (q11EdgeS001G020082Y * q11EdgeS001G020082Y) := pow_two q11EdgeS001G020082Y
  have hBridge16 : (q11EdgeS001G020082Y ^ 2) = N3.frac (11307987040573235196900000000000000) (1004317300925421664792083443068240081) := hBridge15.trans hBridge14
  have hInt17 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1004317300925421664792083443068240081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((603062686064345350698150477189780235609399081 : Int) * 1004317300925421664792083443068240081 + (11307987040573235196900000000000000 : Int) * 25107932523135541619802086076706002025000000) * (25107932523135541619802086076706002025000000 : Int) = (603345385740359681578072977189780235609399081 : Int) * 25107932523135541619802086076706002025000000 * 1004317300925421664792083443068240081 := rfl
  have hBridge21 : ((q11EdgeS001G020082F02U ^ 2) + (q11EdgeS001G020082Y ^ 2)) = N3.frac (603345385740359681578072977189780235609399081) (25107932523135541619802086076706002025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G020082F02LogArgument = N3.frac (603345385740359681578072977189780235609399081) (25107932523135541619802086076706002025000000) := rfl
  have hInt23 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (603345385740359681578072977189780235609399081 : Int) * 25107932523135541619802086076706002025000000 = (603345385740359681578072977189780235609399081 : Int) * 25107932523135541619802086076706002025000000 := rfl
  have hBridge26 : ((q11EdgeS001G020082F02U ^ 2) + (q11EdgeS001G020082Y ^ 2)) = q11EdgeS001G020082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G020082F02AtanArgument_exact : q11EdgeS001G020082F02U / q11EdgeS001G020082Y = q11EdgeS001G020082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G020082F02U = N3.frac (24557334669388397425741) (5010781627963400045000) := rfl
  have hBridge2 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (106339019370000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24557334669388397425741 : Int) * 1002156325592680009 * (531695096850000000000 : Int) = (24557334669388397425741 : Int) * 5010781627963400045000 * (106339019370000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G020082F02U / q11EdgeS001G020082Y) = N3.frac (24557334669388397425741) (531695096850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G020082F02AtanArgument = N3.frac (24557334669388397425741) (531695096850000000000) := rfl
  have hInt10 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24557334669388397425741 : Int) * 531695096850000000000 = (24557334669388397425741 : Int) * 531695096850000000000 := rfl
  have hBridge13 : (q11EdgeS001G020082F02U / q11EdgeS001G020082Y) = q11EdgeS001G020082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G020082F02LogK : Int := 5
def q11EdgeS001G020082F02LogDown : Rat := ((51604183211 : Rat) / 68719476736)
def q11EdgeS001G020082F02LogUp : Rat := ((825666931377 : Rat) / 1099511627776)
def q11EdgeS001G020082F02LogY : Rat := ((-17115293525 : Rat) / 120323659947)
theorem q11EdgeS001G020082F02LogK_exact : logRed q11EdgeS001G020082F02LogArgument = q11EdgeS001G020082F02LogK := by
  have hBridge1 : q11EdgeS001G020082F02LogArgument = N3.frac (603345385740359681578072977189780235609399081) (25107932523135541619802086076706002025000000) := rfl
  have hInt2 : (25107932523135541619802086076706002025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7492231145613775349749756249256559665704679 : Int) * 603345385740359681578072977189780235609399081 + (180038841766082655276934673420394087848976624 : Int) * 25107932523135541619802086076706002025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G020082F02LogArgument.num = (603345385740359681578072977189780235609399081 : Int) ∧ q11EdgeS001G020082F02LogArgument.den = (25107932523135541619802086076706002025000000 : Nat) := N3.canonical hInt2 (-7492231145613775349749756249256559665704679) (180038841766082655276934673420394087848976624) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 603345385740359681578072977189780235609399081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (603345385740359681578072977189780235609399081 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 603345385740359681578072977189780235609399081 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25107932523135541619802086076706002025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25107932523135541619802086076706002025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25107932523135541619802086076706002025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (401726920370168665916833377227296032400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (603345385740359681578072977189780235609399081 : Int) * 1 * (401726920370168665916833377227296032400000000 : Int) = (603345385740359681578072977189780235609399081 : Int) * 25107932523135541619802086076706002025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G020082F02LogArgument / pow2z (4 : Int)) = N3.frac (603345385740359681578072977189780235609399081) (401726920370168665916833377227296032400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (401726920370168665916833377227296032400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401726920370168665916833377227296032399999999 rfl
  have hInt41 : (4 : Int) * 401726920370168665916833377227296032400000000 < (603345385740359681578072977189780235609399081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203128475740404381066885422660156577228197242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G020082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G020082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G020082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 603345385740359681578072977189780235609399081 : Int) - (Nat.log2 25107932523135541619802086076706002025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G020082F02LogArgument (4) he hBridge42
theorem q11EdgeS001G020082F02LogDown_exact : rdn (q11EdgeS001G020082F02LogArgument / pow2z q11EdgeS001G020082F02LogK) = q11EdgeS001G020082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G020082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G020082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G020082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F02LogArgument = N3.frac (603345385740359681578072977189780235609399081) (25107932523135541619802086076706002025000000) := rfl
  have hInt10 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (803453840740337331833666754454592064800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (603345385740359681578072977189780235609399081 : Int) * 1 * (803453840740337331833666754454592064800000000 : Int) = (603345385740359681578072977189780235609399081 : Int) * 25107932523135541619802086076706002025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F02LogArgument / pow2z q11EdgeS001G020082F02LogK) = N3.frac (603345385740359681578072977189780235609399081) (803453840740337331833666754454592064800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (803453840740337331833666754454592064800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (825666931376 : Int) * 803453840740337331833666754454592064800000000 ≤ (603345385740359681578072977189780235609399081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185755593428991182541476251307437710708473856 rfl
  have hInt18 : (603345385740359681578072977189780235609399081 : Int) * 1099511627776 < ((825666931376 : Int)+1) * 803453840740337331833666754454592064800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 617698247311346149292190503147154354091526143 rfl
  have hBridge19 : (rdn (q11EdgeS001G020082F02LogArgument / pow2z q11EdgeS001G020082F02LogK)) = N3.frac (825666931376) 1099511627776 := root129_rdn_cert (825666931376 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G020082F02LogDown = N3.frac (51604183211) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825666931376 : Int) * 68719476736 = (51604183211 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G020082F02LogArgument / pow2z q11EdgeS001G020082F02LogK)) = q11EdgeS001G020082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G020082F02LogUp_exact : rup (q11EdgeS001G020082F02LogArgument / pow2z q11EdgeS001G020082F02LogK) = q11EdgeS001G020082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G020082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G020082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G020082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F02LogArgument = N3.frac (603345385740359681578072977189780235609399081) (25107932523135541619802086076706002025000000) := rfl
  have hInt10 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (803453840740337331833666754454592064800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (603345385740359681578072977189780235609399081 : Int) * 1 * (803453840740337331833666754454592064800000000 : Int) = (603345385740359681578072977189780235609399081 : Int) * 25107932523135541619802086076706002025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F02LogArgument / pow2z q11EdgeS001G020082F02LogK) = N3.frac (603345385740359681578072977189780235609399081) (803453840740337331833666754454592064800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (803453840740337331833666754454592064800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((825666931377 : Int)-1) * 803453840740337331833666754454592064800000000 < (603345385740359681578072977189780235609399081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185755593428991182541476251307437710708473855 rfl
  have hInt18 : (603345385740359681578072977189780235609399081 : Int) * 1099511627776 ≤ (825666931377 : Int) * 803453840740337331833666754454592064800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 617698247311346149292190503147154354091526144 rfl
  have hBridge19 : (rup (q11EdgeS001G020082F02LogArgument / pow2z q11EdgeS001G020082F02LogK)) = N3.frac (825666931377) 1099511627776 := root129_rup_cert (825666931377 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G020082F02LogUp = N3.frac (825666931377) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825666931377 : Int) * 1099511627776 = (825666931377 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G020082F02LogArgument / pow2z q11EdgeS001G020082F02LogK)) = q11EdgeS001G020082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G020082F02LogY_exact : logCoordinate q11EdgeS001G020082F02LogDown = q11EdgeS001G020082F02LogY := by
  have hBridge1 : q11EdgeS001G020082F02LogDown = N3.frac (51604183211) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((51604183211 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-17115293525 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS001G020082F02LogDown - (1 : Rat)) = N3.frac (-17115293525) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((51604183211 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (120323659947 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS001G020082F02LogDown + (1 : Rat)) = N3.frac (120323659947) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (120323659947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (120323659947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-17115293525 : Int) * 68719476736 * (120323659947 : Int) = (-17115293525 : Int) * 68719476736 * (120323659947 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G020082F02LogDown - (1 : Rat)) / (q11EdgeS001G020082F02LogDown + (1 : Rat))) = N3.frac (-17115293525) (120323659947) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G020082F02LogDown = ((q11EdgeS001G020082F02LogDown - (1 : Rat)) / (q11EdgeS001G020082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G020082F02LogDown = N3.frac (-17115293525) (120323659947) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G020082F02LogY = N3.frac (-17115293525) (120323659947) := rfl
  have hInt23 : (120323659947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (120323659947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-17115293525 : Int) * 120323659947 = (-17115293525 : Int) * 120323659947 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G020082F02LogDown = q11EdgeS001G020082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G020082F02LogH0 : Rat := ((166035015121828631317796716849739035041965137633879502649041868073941754320543422189257031770033250334336958684 : Rat) / 164909096366806854375236440332984140156066802818295952907023176837363829816542619818568649708116173268921629309)
def q11EdgeS001G020082F02LogH1 : Rat := ((3843601464650436938640423984320109037389653981740118977869727193217052217689731096014167 : Rat) / 11390493609242239057172481705529049465123994085493464031418799509690154434590504748198501)
def q11EdgeS001G020082F02LogH2 : Rat := ((798309136736379503011117958409422065996307635767788345376515898464 : Rat) / 3933783748763031276666715088631474979909138796068793940699267882945)
def q11EdgeS001G020082F02LogH3 : Rat := ((7887384650623513706299019821853045963862703 : Rat) / 54342349376241264834129421451526421556306421)
def q11EdgeS001G020082F02LogH4 : Rat := ((181696985438245089564 : Rat) / 1608642571449032449201)
def q11EdgeS001G020082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G020082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G020082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G020082F02LogP1 : Rat := ((292933272446906925625 : Rat) / 14477783143041292042809)
def q11EdgeS001G020082F02LogP2 : Rat := ((85809902106453800205309590171589281640625 : Rat) / 209606204736930592931642054170173340288610481)
def q11EdgeS001G020082F02LogP3 : Rat := ((25136575432392243549553089342795592456031491453213974853515625 : Rat) / 3034633177617195556285751639801423555929907071253069611396578081129)
def q11EdgeS001G020082F02LogP4 : Rat := ((7363339299519184337622803202720451026233550893755481403505373761445727691650390625 : Rat) / 43934761064220064934808143721326333651192548615474789835472512394519167104849089743051361)
def q11EdgeS001G020082F02LogP5 : Rat := ((2156967077145070023472860157019640020652552303933729988619214610055691149030408323825779056549072265625 : Rat) / 636077943129112152590197698427224540601971953727712961212803682086974772149521533585907648874162382608697713049)
def q11EdgeS001G020082F02LogP6 : Rat := ((631847424468345305766267175309799437911101805916489653191283160746497150688989279242024500623381123616843283176422119140625 : Rat) / 9208998522695037552984355991745985649800378851939450706332484075011197662292256923218463165338807701093352568920159116069959705914641)
theorem q11EdgeS001G020082F02LogH6_exact : hsum (q11EdgeS001G020082F02LogY ^ 2) 6 0 = q11EdgeS001G020082F02LogH6 := by
  have hBridge1 : q11EdgeS001G020082F02LogY = N3.frac (-17115293525) (120323659947) := rfl
  have hInt2 : (120323659947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120323659947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14477783143041292042809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17115293525 : Int) * (-17115293525 : Int) * (14477783143041292042809 : Int) = (292933272446906925625 : Int) * 120323659947 * 120323659947 := rfl
  have hBridge6 : (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogY) = N3.frac (292933272446906925625) (14477783143041292042809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F02LogY ^ 2) = (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogY) := pow_two q11EdgeS001G020082F02LogY
  have hBridge8 : (q11EdgeS001G020082F02LogY ^ 2) = N3.frac (292933272446906925625) (14477783143041292042809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G020082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G020082F02LogH5_exact : hsum (q11EdgeS001G020082F02LogY ^ 2) 5 1 = q11EdgeS001G020082F02LogH5 := by
  have hBridge1 : q11EdgeS001G020082F02LogY = N3.frac (-17115293525) (120323659947) := rfl
  have hInt2 : (120323659947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120323659947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14477783143041292042809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17115293525 : Int) * (-17115293525 : Int) * (14477783143041292042809 : Int) = (292933272446906925625 : Int) * 120323659947 * 120323659947 := rfl
  have hBridge6 : (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogY) = N3.frac (292933272446906925625) (14477783143041292042809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F02LogY ^ 2) = (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogY) := pow_two q11EdgeS001G020082F02LogY
  have hBridge8 : (q11EdgeS001G020082F02LogY ^ 2) = N3.frac (292933272446906925625) (14477783143041292042809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (14477783143041292042809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (292933272446906925625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14477783143041292042809 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G020082F02LogY ^ 2) * q11EdgeS001G020082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G020082F02LogY ^ 2) * q11EdgeS001G020082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G020082F02LogY ^ 2) * q11EdgeS001G020082F02LogH6)) = q11EdgeS001G020082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082F02LogY ^ 2) 5 0 q11EdgeS001G020082F02LogH6 q11EdgeS001G020082F02LogH5 q11EdgeS001G020082F02LogH6_exact hBridge32
theorem q11EdgeS001G020082F02LogH4_exact : hsum (q11EdgeS001G020082F02LogY ^ 2) 4 2 = q11EdgeS001G020082F02LogH4 := by
  have hBridge1 : q11EdgeS001G020082F02LogY = N3.frac (-17115293525) (120323659947) := rfl
  have hInt2 : (120323659947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120323659947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14477783143041292042809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17115293525 : Int) * (-17115293525 : Int) * (14477783143041292042809 : Int) = (292933272446906925625 : Int) * 120323659947 * 120323659947 := rfl
  have hBridge6 : (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogY) = N3.frac (292933272446906925625) (14477783143041292042809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F02LogY ^ 2) = (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogY) := pow_two q11EdgeS001G020082F02LogY
  have hBridge8 : (q11EdgeS001G020082F02LogY ^ 2) = N3.frac (292933272446906925625) (14477783143041292042809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F02LogH4 = N3.frac (181696985438245089564) (1608642571449032449201) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (14477783143041292042809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14477783143041292042809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (292933272446906925625 : Int) * (1 : Int) * (14477783143041292042809 : Int) = (26630297495173356875 : Int) * 14477783143041292042809 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G020082F02LogY ^ 2) * q11EdgeS001G020082F02LogH5) = N3.frac (26630297495173356875) (14477783143041292042809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14477783143041292042809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1608642571449032449201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14477783143041292042809 + (26630297495173356875 : Int) * 9) * (1608642571449032449201 : Int) = (181696985438245089564 : Int) * 9 * 14477783143041292042809 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G020082F02LogY ^ 2) * q11EdgeS001G020082F02LogH5)) = N3.frac (181696985438245089564) (1608642571449032449201) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1608642571449032449201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1608642571449032449201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (181696985438245089564 : Int) * 1608642571449032449201 = (181696985438245089564 : Int) * 1608642571449032449201 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G020082F02LogY ^ 2) * q11EdgeS001G020082F02LogH5)) = q11EdgeS001G020082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082F02LogY ^ 2) 4 1 q11EdgeS001G020082F02LogH5 q11EdgeS001G020082F02LogH4 q11EdgeS001G020082F02LogH5_exact hBridge32
theorem q11EdgeS001G020082F02LogH3_exact : hsum (q11EdgeS001G020082F02LogY ^ 2) 3 3 = q11EdgeS001G020082F02LogH3 := by
  have hBridge1 : q11EdgeS001G020082F02LogY = N3.frac (-17115293525) (120323659947) := rfl
  have hInt2 : (120323659947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120323659947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14477783143041292042809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17115293525 : Int) * (-17115293525 : Int) * (14477783143041292042809 : Int) = (292933272446906925625 : Int) * 120323659947 * 120323659947 := rfl
  have hBridge6 : (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogY) = N3.frac (292933272446906925625) (14477783143041292042809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F02LogY ^ 2) = (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogY) := pow_two q11EdgeS001G020082F02LogY
  have hBridge8 : (q11EdgeS001G020082F02LogY ^ 2) = N3.frac (292933272446906925625) (14477783143041292042809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F02LogH3 = N3.frac (7887384650623513706299019821853045963862703) (54342349376241264834129421451526421556306421) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082F02LogH4 = N3.frac (181696985438245089564) (1608642571449032449201) := rfl
  have hInt19 : (14477783143041292042809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1608642571449032449201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7763192768034466404875631635932345936615203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (292933272446906925625 : Int) * (181696985438245089564 : Int) * (7763192768034466404875631635932345936615203 : Int) = (17741697512721043060484026560100003892500 : Int) * 14477783143041292042809 * 1608642571449032449201 := rfl
  have hBridge23 : ((q11EdgeS001G020082F02LogY ^ 2) * q11EdgeS001G020082F02LogH4) = N3.frac (17741697512721043060484026560100003892500) (7763192768034466404875631635932345936615203) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7763192768034466404875631635932345936615203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54342349376241264834129421451526421556306421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7763192768034466404875631635932345936615203 + (17741697512721043060484026560100003892500 : Int) * 7) * (54342349376241264834129421451526421556306421 : Int) = (7887384650623513706299019821853045963862703 : Int) * 7 * 7763192768034466404875631635932345936615203 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G020082F02LogY ^ 2) * q11EdgeS001G020082F02LogH4)) = N3.frac (7887384650623513706299019821853045963862703) (54342349376241264834129421451526421556306421) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54342349376241264834129421451526421556306421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54342349376241264834129421451526421556306421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7887384650623513706299019821853045963862703 : Int) * 54342349376241264834129421451526421556306421 = (7887384650623513706299019821853045963862703 : Int) * 54342349376241264834129421451526421556306421 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G020082F02LogY ^ 2) * q11EdgeS001G020082F02LogH4)) = q11EdgeS001G020082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082F02LogY ^ 2) 3 2 q11EdgeS001G020082F02LogH4 q11EdgeS001G020082F02LogH3 q11EdgeS001G020082F02LogH4_exact hBridge32
theorem q11EdgeS001G020082F02LogH2_exact : hsum (q11EdgeS001G020082F02LogY ^ 2) 2 4 = q11EdgeS001G020082F02LogH2 := by
  have hBridge1 : q11EdgeS001G020082F02LogY = N3.frac (-17115293525) (120323659947) := rfl
  have hInt2 : (120323659947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120323659947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14477783143041292042809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17115293525 : Int) * (-17115293525 : Int) * (14477783143041292042809 : Int) = (292933272446906925625 : Int) * 120323659947 * 120323659947 := rfl
  have hBridge6 : (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogY) = N3.frac (292933272446906925625) (14477783143041292042809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F02LogY ^ 2) = (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogY) := pow_two q11EdgeS001G020082F02LogY
  have hBridge8 : (q11EdgeS001G020082F02LogY ^ 2) = N3.frac (292933272446906925625) (14477783143041292042809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F02LogH2 = N3.frac (798309136736379503011117958409422065996307635767788345376515898464) (3933783748763031276666715088631474979909138796068793940699267882945) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082F02LogH3 = N3.frac (7887384650623513706299019821853045963862703) (54342349376241264834129421451526421556306421) := rfl
  have hInt19 : (14477783143041292042809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54342349376241264834129421451526421556306421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (786756749752606255333343017726294995981827759213758788139853576589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (292933272446906925625 : Int) * (7887384650623513706299019821853045963862703 : Int) * (786756749752606255333343017726294995981827759213758788139853576589 : Int) = (2310477396754649535554988136625414002895975310805911447332464375 : Int) * 14477783143041292042809 * 54342349376241264834129421451526421556306421 := rfl
  have hBridge23 : ((q11EdgeS001G020082F02LogY ^ 2) * q11EdgeS001G020082F02LogH3) = N3.frac (2310477396754649535554988136625414002895975310805911447332464375) (786756749752606255333343017726294995981827759213758788139853576589) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (786756749752606255333343017726294995981827759213758788139853576589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3933783748763031276666715088631474979909138796068793940699267882945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 786756749752606255333343017726294995981827759213758788139853576589 + (2310477396754649535554988136625414002895975310805911447332464375 : Int) * 5) * (3933783748763031276666715088631474979909138796068793940699267882945 : Int) = (798309136736379503011117958409422065996307635767788345376515898464 : Int) * 5 * 786756749752606255333343017726294995981827759213758788139853576589 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G020082F02LogY ^ 2) * q11EdgeS001G020082F02LogH3)) = N3.frac (798309136736379503011117958409422065996307635767788345376515898464) (3933783748763031276666715088631474979909138796068793940699267882945) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3933783748763031276666715088631474979909138796068793940699267882945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3933783748763031276666715088631474979909138796068793940699267882945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (798309136736379503011117958409422065996307635767788345376515898464 : Int) * 3933783748763031276666715088631474979909138796068793940699267882945 = (798309136736379503011117958409422065996307635767788345376515898464 : Int) * 3933783748763031276666715088631474979909138796068793940699267882945 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G020082F02LogY ^ 2) * q11EdgeS001G020082F02LogH3)) = q11EdgeS001G020082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082F02LogY ^ 2) 2 3 q11EdgeS001G020082F02LogH3 q11EdgeS001G020082F02LogH2 q11EdgeS001G020082F02LogH3_exact hBridge32
theorem q11EdgeS001G020082F02LogH1_exact : hsum (q11EdgeS001G020082F02LogY ^ 2) 1 5 = q11EdgeS001G020082F02LogH1 := by
  have hBridge1 : q11EdgeS001G020082F02LogY = N3.frac (-17115293525) (120323659947) := rfl
  have hInt2 : (120323659947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120323659947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14477783143041292042809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17115293525 : Int) * (-17115293525 : Int) * (14477783143041292042809 : Int) = (292933272446906925625 : Int) * 120323659947 * 120323659947 := rfl
  have hBridge6 : (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogY) = N3.frac (292933272446906925625) (14477783143041292042809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F02LogY ^ 2) = (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogY) := pow_two q11EdgeS001G020082F02LogY
  have hBridge8 : (q11EdgeS001G020082F02LogY ^ 2) = N3.frac (292933272446906925625) (14477783143041292042809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F02LogH1 = N3.frac (3843601464650436938640423984320109037389653981740118977869727193217052217689731096014167) (11390493609242239057172481705529049465123994085493464031418799509690154434590504748198501) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082F02LogH2 = N3.frac (798309136736379503011117958409422065996307635767788345376515898464) (3933783748763031276666715088631474979909138796068793940699267882945) := rfl
  have hInt19 : (14477783143041292042809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3933783748763031276666715088631474979909138796068793940699267882945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11390493609242239057172481705529049465123994085493464031418799509690154434590504748198501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (292933272446906925625 : Int) * (798309136736379503011117958409422065996307635767788345376515898464 : Int) * (11390493609242239057172481705529049465123994085493464031418799509690154434590504748198501 : Int) = (46770261569690586249596749143759215681655953242297634063460689987000739492896179948000 : Int) * 14477783143041292042809 * 3933783748763031276666715088631474979909138796068793940699267882945 := rfl
  have hBridge23 : ((q11EdgeS001G020082F02LogY ^ 2) * q11EdgeS001G020082F02LogH2) = N3.frac (46770261569690586249596749143759215681655953242297634063460689987000739492896179948000) (11390493609242239057172481705529049465123994085493464031418799509690154434590504748198501) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11390493609242239057172481705529049465123994085493464031418799509690154434590504748198501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11390493609242239057172481705529049465123994085493464031418799509690154434590504748198501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11390493609242239057172481705529049465123994085493464031418799509690154434590504748198501 + (46770261569690586249596749143759215681655953242297634063460689987000739492896179948000 : Int) * 3) * (11390493609242239057172481705529049465123994085493464031418799509690154434590504748198501 : Int) = (3843601464650436938640423984320109037389653981740118977869727193217052217689731096014167 : Int) * 3 * 11390493609242239057172481705529049465123994085493464031418799509690154434590504748198501 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G020082F02LogY ^ 2) * q11EdgeS001G020082F02LogH2)) = N3.frac (3843601464650436938640423984320109037389653981740118977869727193217052217689731096014167) (11390493609242239057172481705529049465123994085493464031418799509690154434590504748198501) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11390493609242239057172481705529049465123994085493464031418799509690154434590504748198501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11390493609242239057172481705529049465123994085493464031418799509690154434590504748198501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3843601464650436938640423984320109037389653981740118977869727193217052217689731096014167 : Int) * 11390493609242239057172481705529049465123994085493464031418799509690154434590504748198501 = (3843601464650436938640423984320109037389653981740118977869727193217052217689731096014167 : Int) * 11390493609242239057172481705529049465123994085493464031418799509690154434590504748198501 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G020082F02LogY ^ 2) * q11EdgeS001G020082F02LogH2)) = q11EdgeS001G020082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082F02LogY ^ 2) 1 4 q11EdgeS001G020082F02LogH2 q11EdgeS001G020082F02LogH1 q11EdgeS001G020082F02LogH2_exact hBridge32
theorem q11EdgeS001G020082F02LogH0_exact : hsum (q11EdgeS001G020082F02LogY ^ 2) 0 6 = q11EdgeS001G020082F02LogH0 := by
  have hBridge1 : q11EdgeS001G020082F02LogY = N3.frac (-17115293525) (120323659947) := rfl
  have hInt2 : (120323659947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120323659947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14477783143041292042809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17115293525 : Int) * (-17115293525 : Int) * (14477783143041292042809 : Int) = (292933272446906925625 : Int) * 120323659947 * 120323659947 := rfl
  have hBridge6 : (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogY) = N3.frac (292933272446906925625) (14477783143041292042809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F02LogY ^ 2) = (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogY) := pow_two q11EdgeS001G020082F02LogY
  have hBridge8 : (q11EdgeS001G020082F02LogY ^ 2) = N3.frac (292933272446906925625) (14477783143041292042809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F02LogH0 = N3.frac (166035015121828631317796716849739035041965137633879502649041868073941754320543422189257031770033250334336958684) (164909096366806854375236440332984140156066802818295952907023176837363829816542619818568649708116173268921629309) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082F02LogH1 = N3.frac (3843601464650436938640423984320109037389653981740118977869727193217052217689731096014167) (11390493609242239057172481705529049465123994085493464031418799509690154434590504748198501) := rfl
  have hInt19 : (14477783143041292042809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11390493609242239057172481705529049465123994085493464031418799509690154434590504748198501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (164909096366806854375236440332984140156066802818295952907023176837363829816542619818568649708116173268921629309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (292933272446906925625 : Int) * (3843601464650436938640423984320109037389653981740118977869727193217052217689731096014167 : Int) * (164909096366806854375236440332984140156066802818295952907023176837363829816542619818568649708116173268921629309 : Int) = (1125918755021776942560276516754894885898334815583549742018691236577924504000802370688382061917077065415329375 : Int) * 14477783143041292042809 * 11390493609242239057172481705529049465123994085493464031418799509690154434590504748198501 := rfl
  have hBridge23 : ((q11EdgeS001G020082F02LogY ^ 2) * q11EdgeS001G020082F02LogH1) = N3.frac (1125918755021776942560276516754894885898334815583549742018691236577924504000802370688382061917077065415329375) (164909096366806854375236440332984140156066802818295952907023176837363829816542619818568649708116173268921629309) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (164909096366806854375236440332984140156066802818295952907023176837363829816542619818568649708116173268921629309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (164909096366806854375236440332984140156066802818295952907023176837363829816542619818568649708116173268921629309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 164909096366806854375236440332984140156066802818295952907023176837363829816542619818568649708116173268921629309 + (1125918755021776942560276516754894885898334815583549742018691236577924504000802370688382061917077065415329375 : Int) * 1) * (164909096366806854375236440332984140156066802818295952907023176837363829816542619818568649708116173268921629309 : Int) = (166035015121828631317796716849739035041965137633879502649041868073941754320543422189257031770033250334336958684 : Int) * 1 * 164909096366806854375236440332984140156066802818295952907023176837363829816542619818568649708116173268921629309 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G020082F02LogY ^ 2) * q11EdgeS001G020082F02LogH1)) = N3.frac (166035015121828631317796716849739035041965137633879502649041868073941754320543422189257031770033250334336958684) (164909096366806854375236440332984140156066802818295952907023176837363829816542619818568649708116173268921629309) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (164909096366806854375236440332984140156066802818295952907023176837363829816542619818568649708116173268921629309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (164909096366806854375236440332984140156066802818295952907023176837363829816542619818568649708116173268921629309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (166035015121828631317796716849739035041965137633879502649041868073941754320543422189257031770033250334336958684 : Int) * 164909096366806854375236440332984140156066802818295952907023176837363829816542619818568649708116173268921629309 = (166035015121828631317796716849739035041965137633879502649041868073941754320543422189257031770033250334336958684 : Int) * 164909096366806854375236440332984140156066802818295952907023176837363829816542619818568649708116173268921629309 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G020082F02LogY ^ 2) * q11EdgeS001G020082F02LogH1)) = q11EdgeS001G020082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082F02LogY ^ 2) 0 5 q11EdgeS001G020082F02LogH1 q11EdgeS001G020082F02LogH0 q11EdgeS001G020082F02LogH1_exact hBridge32
theorem q11EdgeS001G020082F02LogP0_exact : (q11EdgeS001G020082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G020082F02LogP0 := by
  have hBridge1 : q11EdgeS001G020082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G020082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G020082F02LogP1_exact : (q11EdgeS001G020082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G020082F02LogP1 := by
  have hBridge1 : q11EdgeS001G020082F02LogP1 = N3.frac (292933272446906925625) (14477783143041292042809) := rfl
  have hBridge2 : q11EdgeS001G020082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G020082F02LogY = N3.frac (-17115293525) (120323659947) := rfl
  have hInt4 : (120323659947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120323659947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14477783143041292042809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17115293525 : Int) * (-17115293525 : Int) * (14477783143041292042809 : Int) = (292933272446906925625 : Int) * 120323659947 * 120323659947 := rfl
  have hBridge8 : (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogY) = N3.frac (292933272446906925625) (14477783143041292042809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F02LogY ^ 2) = (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogY) := pow_two q11EdgeS001G020082F02LogY
  have hBridge10 : (q11EdgeS001G020082F02LogY ^ 2) = N3.frac (292933272446906925625) (14477783143041292042809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14477783143041292042809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14477783143041292042809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (292933272446906925625 : Int) * (14477783143041292042809 : Int) = (292933272446906925625 : Int) * 1 * 14477783143041292042809 := rfl
  have hBridge15 : (q11EdgeS001G020082F02LogP0 * (q11EdgeS001G020082F02LogY ^ 2)) = N3.frac (292933272446906925625) (14477783143041292042809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14477783143041292042809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14477783143041292042809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (292933272446906925625 : Int) * 14477783143041292042809 = (292933272446906925625 : Int) * 14477783143041292042809 := rfl
  have hBridge19 : (q11EdgeS001G020082F02LogP0 * (q11EdgeS001G020082F02LogY ^ 2)) = q11EdgeS001G020082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F02LogY ^ 2) 0 q11EdgeS001G020082F02LogP0 q11EdgeS001G020082F02LogP1 q11EdgeS001G020082F02LogP0_exact hBridge19
theorem q11EdgeS001G020082F02LogP2_exact : (q11EdgeS001G020082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G020082F02LogP2 := by
  have hBridge1 : q11EdgeS001G020082F02LogP2 = N3.frac (85809902106453800205309590171589281640625) (209606204736930592931642054170173340288610481) := rfl
  have hBridge2 : q11EdgeS001G020082F02LogP1 = N3.frac (292933272446906925625) (14477783143041292042809) := rfl
  have hBridge3 : q11EdgeS001G020082F02LogY = N3.frac (-17115293525) (120323659947) := rfl
  have hInt4 : (120323659947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120323659947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14477783143041292042809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17115293525 : Int) * (-17115293525 : Int) * (14477783143041292042809 : Int) = (292933272446906925625 : Int) * 120323659947 * 120323659947 := rfl
  have hBridge8 : (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogY) = N3.frac (292933272446906925625) (14477783143041292042809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F02LogY ^ 2) = (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogY) := pow_two q11EdgeS001G020082F02LogY
  have hBridge10 : (q11EdgeS001G020082F02LogY ^ 2) = N3.frac (292933272446906925625) (14477783143041292042809) := hBridge9.trans hBridge8
  have hInt11 : (14477783143041292042809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14477783143041292042809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (209606204736930592931642054170173340288610481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (292933272446906925625 : Int) * (292933272446906925625 : Int) * (209606204736930592931642054170173340288610481 : Int) = (85809902106453800205309590171589281640625 : Int) * 14477783143041292042809 * 14477783143041292042809 := rfl
  have hBridge15 : (q11EdgeS001G020082F02LogP1 * (q11EdgeS001G020082F02LogY ^ 2)) = N3.frac (85809902106453800205309590171589281640625) (209606204736930592931642054170173340288610481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (209606204736930592931642054170173340288610481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (209606204736930592931642054170173340288610481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85809902106453800205309590171589281640625 : Int) * 209606204736930592931642054170173340288610481 = (85809902106453800205309590171589281640625 : Int) * 209606204736930592931642054170173340288610481 := rfl
  have hBridge19 : (q11EdgeS001G020082F02LogP1 * (q11EdgeS001G020082F02LogY ^ 2)) = q11EdgeS001G020082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F02LogY ^ 2) 1 q11EdgeS001G020082F02LogP1 q11EdgeS001G020082F02LogP2 q11EdgeS001G020082F02LogP1_exact hBridge19
theorem q11EdgeS001G020082F02LogP3_exact : (q11EdgeS001G020082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G020082F02LogP3 := by
  have hBridge1 : q11EdgeS001G020082F02LogP3 = N3.frac (25136575432392243549553089342795592456031491453213974853515625) (3034633177617195556285751639801423555929907071253069611396578081129) := rfl
  have hBridge2 : q11EdgeS001G020082F02LogP2 = N3.frac (85809902106453800205309590171589281640625) (209606204736930592931642054170173340288610481) := rfl
  have hBridge3 : q11EdgeS001G020082F02LogY = N3.frac (-17115293525) (120323659947) := rfl
  have hInt4 : (120323659947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120323659947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14477783143041292042809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17115293525 : Int) * (-17115293525 : Int) * (14477783143041292042809 : Int) = (292933272446906925625 : Int) * 120323659947 * 120323659947 := rfl
  have hBridge8 : (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogY) = N3.frac (292933272446906925625) (14477783143041292042809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F02LogY ^ 2) = (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogY) := pow_two q11EdgeS001G020082F02LogY
  have hBridge10 : (q11EdgeS001G020082F02LogY ^ 2) = N3.frac (292933272446906925625) (14477783143041292042809) := hBridge9.trans hBridge8
  have hInt11 : (209606204736930592931642054170173340288610481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14477783143041292042809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3034633177617195556285751639801423555929907071253069611396578081129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85809902106453800205309590171589281640625 : Int) * (292933272446906925625 : Int) * (3034633177617195556285751639801423555929907071253069611396578081129 : Int) = (25136575432392243549553089342795592456031491453213974853515625 : Int) * 209606204736930592931642054170173340288610481 * 14477783143041292042809 := rfl
  have hBridge15 : (q11EdgeS001G020082F02LogP2 * (q11EdgeS001G020082F02LogY ^ 2)) = N3.frac (25136575432392243549553089342795592456031491453213974853515625) (3034633177617195556285751639801423555929907071253069611396578081129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3034633177617195556285751639801423555929907071253069611396578081129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3034633177617195556285751639801423555929907071253069611396578081129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25136575432392243549553089342795592456031491453213974853515625 : Int) * 3034633177617195556285751639801423555929907071253069611396578081129 = (25136575432392243549553089342795592456031491453213974853515625 : Int) * 3034633177617195556285751639801423555929907071253069611396578081129 := rfl
  have hBridge19 : (q11EdgeS001G020082F02LogP2 * (q11EdgeS001G020082F02LogY ^ 2)) = q11EdgeS001G020082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F02LogY ^ 2) 2 q11EdgeS001G020082F02LogP2 q11EdgeS001G020082F02LogP3 q11EdgeS001G020082F02LogP2_exact hBridge19
theorem q11EdgeS001G020082F02LogP4_exact : (q11EdgeS001G020082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G020082F02LogP4 := by
  have hBridge1 : q11EdgeS001G020082F02LogP4 = N3.frac (7363339299519184337622803202720451026233550893755481403505373761445727691650390625) (43934761064220064934808143721326333651192548615474789835472512394519167104849089743051361) := rfl
  have hBridge2 : q11EdgeS001G020082F02LogP3 = N3.frac (25136575432392243549553089342795592456031491453213974853515625) (3034633177617195556285751639801423555929907071253069611396578081129) := rfl
  have hBridge3 : q11EdgeS001G020082F02LogY = N3.frac (-17115293525) (120323659947) := rfl
  have hInt4 : (120323659947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120323659947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14477783143041292042809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17115293525 : Int) * (-17115293525 : Int) * (14477783143041292042809 : Int) = (292933272446906925625 : Int) * 120323659947 * 120323659947 := rfl
  have hBridge8 : (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogY) = N3.frac (292933272446906925625) (14477783143041292042809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F02LogY ^ 2) = (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogY) := pow_two q11EdgeS001G020082F02LogY
  have hBridge10 : (q11EdgeS001G020082F02LogY ^ 2) = N3.frac (292933272446906925625) (14477783143041292042809) := hBridge9.trans hBridge8
  have hInt11 : (3034633177617195556285751639801423555929907071253069611396578081129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14477783143041292042809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43934761064220064934808143721326333651192548615474789835472512394519167104849089743051361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25136575432392243549553089342795592456031491453213974853515625 : Int) * (292933272446906925625 : Int) * (43934761064220064934808143721326333651192548615474789835472512394519167104849089743051361 : Int) = (7363339299519184337622803202720451026233550893755481403505373761445727691650390625 : Int) * 3034633177617195556285751639801423555929907071253069611396578081129 * 14477783143041292042809 := rfl
  have hBridge15 : (q11EdgeS001G020082F02LogP3 * (q11EdgeS001G020082F02LogY ^ 2)) = N3.frac (7363339299519184337622803202720451026233550893755481403505373761445727691650390625) (43934761064220064934808143721326333651192548615474789835472512394519167104849089743051361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43934761064220064934808143721326333651192548615474789835472512394519167104849089743051361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43934761064220064934808143721326333651192548615474789835472512394519167104849089743051361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7363339299519184337622803202720451026233550893755481403505373761445727691650390625 : Int) * 43934761064220064934808143721326333651192548615474789835472512394519167104849089743051361 = (7363339299519184337622803202720451026233550893755481403505373761445727691650390625 : Int) * 43934761064220064934808143721326333651192548615474789835472512394519167104849089743051361 := rfl
  have hBridge19 : (q11EdgeS001G020082F02LogP3 * (q11EdgeS001G020082F02LogY ^ 2)) = q11EdgeS001G020082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F02LogY ^ 2) 3 q11EdgeS001G020082F02LogP3 q11EdgeS001G020082F02LogP4 q11EdgeS001G020082F02LogP3_exact hBridge19
theorem q11EdgeS001G020082F02LogP5_exact : (q11EdgeS001G020082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G020082F02LogP5 := by
  have hBridge1 : q11EdgeS001G020082F02LogP5 = N3.frac (2156967077145070023472860157019640020652552303933729988619214610055691149030408323825779056549072265625) (636077943129112152590197698427224540601971953727712961212803682086974772149521533585907648874162382608697713049) := rfl
  have hBridge2 : q11EdgeS001G020082F02LogP4 = N3.frac (7363339299519184337622803202720451026233550893755481403505373761445727691650390625) (43934761064220064934808143721326333651192548615474789835472512394519167104849089743051361) := rfl
  have hBridge3 : q11EdgeS001G020082F02LogY = N3.frac (-17115293525) (120323659947) := rfl
  have hInt4 : (120323659947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120323659947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14477783143041292042809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17115293525 : Int) * (-17115293525 : Int) * (14477783143041292042809 : Int) = (292933272446906925625 : Int) * 120323659947 * 120323659947 := rfl
  have hBridge8 : (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogY) = N3.frac (292933272446906925625) (14477783143041292042809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F02LogY ^ 2) = (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogY) := pow_two q11EdgeS001G020082F02LogY
  have hBridge10 : (q11EdgeS001G020082F02LogY ^ 2) = N3.frac (292933272446906925625) (14477783143041292042809) := hBridge9.trans hBridge8
  have hInt11 : (43934761064220064934808143721326333651192548615474789835472512394519167104849089743051361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14477783143041292042809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (636077943129112152590197698427224540601971953727712961212803682086974772149521533585907648874162382608697713049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7363339299519184337622803202720451026233550893755481403505373761445727691650390625 : Int) * (292933272446906925625 : Int) * (636077943129112152590197698427224540601971953727712961212803682086974772149521533585907648874162382608697713049 : Int) = (2156967077145070023472860157019640020652552303933729988619214610055691149030408323825779056549072265625 : Int) * 43934761064220064934808143721326333651192548615474789835472512394519167104849089743051361 * 14477783143041292042809 := rfl
  have hBridge15 : (q11EdgeS001G020082F02LogP4 * (q11EdgeS001G020082F02LogY ^ 2)) = N3.frac (2156967077145070023472860157019640020652552303933729988619214610055691149030408323825779056549072265625) (636077943129112152590197698427224540601971953727712961212803682086974772149521533585907648874162382608697713049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (636077943129112152590197698427224540601971953727712961212803682086974772149521533585907648874162382608697713049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (636077943129112152590197698427224540601971953727712961212803682086974772149521533585907648874162382608697713049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2156967077145070023472860157019640020652552303933729988619214610055691149030408323825779056549072265625 : Int) * 636077943129112152590197698427224540601971953727712961212803682086974772149521533585907648874162382608697713049 = (2156967077145070023472860157019640020652552303933729988619214610055691149030408323825779056549072265625 : Int) * 636077943129112152590197698427224540601971953727712961212803682086974772149521533585907648874162382608697713049 := rfl
  have hBridge19 : (q11EdgeS001G020082F02LogP4 * (q11EdgeS001G020082F02LogY ^ 2)) = q11EdgeS001G020082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F02LogY ^ 2) 4 q11EdgeS001G020082F02LogP4 q11EdgeS001G020082F02LogP5 q11EdgeS001G020082F02LogP4_exact hBridge19
theorem q11EdgeS001G020082F02LogP6_exact : (q11EdgeS001G020082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G020082F02LogP6 := by
  have hBridge1 : q11EdgeS001G020082F02LogP6 = N3.frac (631847424468345305766267175309799437911101805916489653191283160746497150688989279242024500623381123616843283176422119140625) (9208998522695037552984355991745985649800378851939450706332484075011197662292256923218463165338807701093352568920159116069959705914641) := rfl
  have hBridge2 : q11EdgeS001G020082F02LogP5 = N3.frac (2156967077145070023472860157019640020652552303933729988619214610055691149030408323825779056549072265625) (636077943129112152590197698427224540601971953727712961212803682086974772149521533585907648874162382608697713049) := rfl
  have hBridge3 : q11EdgeS001G020082F02LogY = N3.frac (-17115293525) (120323659947) := rfl
  have hInt4 : (120323659947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120323659947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14477783143041292042809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17115293525 : Int) * (-17115293525 : Int) * (14477783143041292042809 : Int) = (292933272446906925625 : Int) * 120323659947 * 120323659947 := rfl
  have hBridge8 : (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogY) = N3.frac (292933272446906925625) (14477783143041292042809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F02LogY ^ 2) = (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogY) := pow_two q11EdgeS001G020082F02LogY
  have hBridge10 : (q11EdgeS001G020082F02LogY ^ 2) = N3.frac (292933272446906925625) (14477783143041292042809) := hBridge9.trans hBridge8
  have hInt11 : (636077943129112152590197698427224540601971953727712961212803682086974772149521533585907648874162382608697713049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14477783143041292042809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9208998522695037552984355991745985649800378851939450706332484075011197662292256923218463165338807701093352568920159116069959705914641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2156967077145070023472860157019640020652552303933729988619214610055691149030408323825779056549072265625 : Int) * (292933272446906925625 : Int) * (9208998522695037552984355991745985649800378851939450706332484075011197662292256923218463165338807701093352568920159116069959705914641 : Int) = (631847424468345305766267175309799437911101805916489653191283160746497150688989279242024500623381123616843283176422119140625 : Int) * 636077943129112152590197698427224540601971953727712961212803682086974772149521533585907648874162382608697713049 * 14477783143041292042809 := rfl
  have hBridge15 : (q11EdgeS001G020082F02LogP5 * (q11EdgeS001G020082F02LogY ^ 2)) = N3.frac (631847424468345305766267175309799437911101805916489653191283160746497150688989279242024500623381123616843283176422119140625) (9208998522695037552984355991745985649800378851939450706332484075011197662292256923218463165338807701093352568920159116069959705914641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9208998522695037552984355991745985649800378851939450706332484075011197662292256923218463165338807701093352568920159116069959705914641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9208998522695037552984355991745985649800378851939450706332484075011197662292256923218463165338807701093352568920159116069959705914641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (631847424468345305766267175309799437911101805916489653191283160746497150688989279242024500623381123616843283176422119140625 : Int) * 9208998522695037552984355991745985649800378851939450706332484075011197662292256923218463165338807701093352568920159116069959705914641 = (631847424468345305766267175309799437911101805916489653191283160746497150688989279242024500623381123616843283176422119140625 : Int) * 9208998522695037552984355991745985649800378851939450706332484075011197662292256923218463165338807701093352568920159116069959705914641 := rfl
  have hBridge19 : (q11EdgeS001G020082F02LogP5 * (q11EdgeS001G020082F02LogY ^ 2)) = q11EdgeS001G020082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F02LogY ^ 2) 5 q11EdgeS001G020082F02LogP5 q11EdgeS001G020082F02LogP6 q11EdgeS001G020082F02LogP5_exact hBridge19
def q11EdgeS001G020082F02LogPositive : QI := ⟨((3495683891895 : Rat) / 1099511627776), ((3495683891941 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G020082F02LogPositive_exact : logPos q11EdgeS001G020082F02LogArgument q11EdgeS001G020082F02LogK = q11EdgeS001G020082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G020082F02LogArgument q11EdgeS001G020082F02LogK q11EdgeS001G020082F02LogDown q11EdgeS001G020082F02LogUp q11EdgeS001G020082F02LogY q11EdgeS001G020082F02LogH0 q11EdgeS001G020082F02LogP6 q11EdgeS001G020082F02LogPositive
    q11EdgeS001G020082F02LogDown_exact q11EdgeS001G020082F02LogUp_exact q11EdgeS001G020082F02LogY_exact q11EdgeS001G020082F02LogH0_exact q11EdgeS001G020082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082F02LogDown = N3.frac (51604183211) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G020082F02LogUp = N3.frac (825666931377) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G020082F02LogY = N3.frac (-17115293525) (120323659947) := rfl
  have hBridge7 : q11EdgeS001G020082F02LogH0 = N3.frac (166035015121828631317796716849739035041965137633879502649041868073941754320543422189257031770033250334336958684) (164909096366806854375236440332984140156066802818295952907023176837363829816542619818568649708116173268921629309) := rfl
  have hBridge8 : q11EdgeS001G020082F02LogP6 = N3.frac (631847424468345305766267175309799437911101805916489653191283160746497150688989279242024500623381123616843283176422119140625) (9208998522695037552984355991745985649800378851939450706332484075011197662292256923218463165338807701093352568920159116069959705914641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (51604183211 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51604183210 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G020082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (120323659947 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120323659946 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-17115293525 : Int) * 1 < (0 : Int) * 120323659947 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17115293524 rfl
  have hBridge16 : q11EdgeS001G020082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G020082F02LogY) = N3.frac (17115293525) (120323659947) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-17115293525) (120323659947))
  have hInt18 : (120323659947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (164909096366806854375236440332984140156066802818295952907023176837363829816542619818568649708116173268921629309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19842466033406721124074698584348739127882769491324143467590982837826612382763253582281957043754331238380657508369304586623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-17115293525 : Int) * (166035015121828631317796716849739035041965137633879502649041868073941754320543422189257031770033250334336958684 : Int) * (19842466033406721124074698584348739127882769491324143467590982837826612382763253582281957043754331238380657508369304586623 : Int) = (-2841738019237910659753098365164596904393494023420871672319366632099839528949537608277132200414369378481981434132457721100 : Int) * 120323659947 * 164909096366806854375236440332984140156066802818295952907023176837363829816542619818568649708116173268921629309 := rfl
  have hBridge22 : (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogH0) = N3.frac (-2841738019237910659753098365164596904393494023420871672319366632099839528949537608277132200414369378481981434132457721100) (19842466033406721124074698584348739127882769491324143467590982837826612382763253582281957043754331238380657508369304586623) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19842466033406721124074698584348739127882769491324143467590982837826612382763253582281957043754331238380657508369304586623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19842466033406721124074698584348739127882769491324143467590982837826612382763253582281957043754331238380657508369304586623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2841738019237910659753098365164596904393494023420871672319366632099839528949537608277132200414369378481981434132457721100 : Int) * (19842466033406721124074698584348739127882769491324143467590982837826612382763253582281957043754331238380657508369304586623 : Int) = (-5683476038475821319506196730329193808786988046841743344638733264199679057899075216554264400828738756963962868264915442200 : Int) * 1 * 19842466033406721124074698584348739127882769491324143467590982837826612382763253582281957043754331238380657508369304586623 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogH0)) = N3.frac (-5683476038475821319506196730329193808786988046841743344638733264199679057899075216554264400828738756963962868264915442200) (19842466033406721124074698584348739127882769491324143467590982837826612382763253582281957043754331238380657508369304586623) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (120323659947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9208998522695037552984355991745985649800378851939450706332484075011197662292256923218463165338807701093352568920159116069959705914641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1108060406697183060509684645361635916128922613412532728222718773361440187734854866560494850698171934868781374604928106475133934716465388292584027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17115293525 : Int) * (631847424468345305766267175309799437911101805916489653191283160746497150688989279242024500623381123616843283176422119140625 : Int) * (1108060406697183060509684645361635916128922613412532728222718773361440187734854866560494850698171934868781374604928106475133934716465388292584027 : Int) = (10814254132790996979245537748999850188728520264418302051994264267566056849618207499805438843410713408646582425489158928394317626953125 : Int) * 120323659947 * 9208998522695037552984355991745985649800378851939450706332484075011197662292256923218463165338807701093352568920159116069959705914641 := rfl
  have hBridge32 : ((-q11EdgeS001G020082F02LogY) * q11EdgeS001G020082F02LogP6) = N3.frac (10814254132790996979245537748999850188728520264418302051994264267566056849618207499805438843410713408646582425489158928394317626953125) (1108060406697183060509684645361635916128922613412532728222718773361440187734854866560494850698171934868781374604928106475133934716465388292584027) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (120323659947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (120323659947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (14477783143041292042809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-17115293525 : Int) * (-17115293525 : Int) * (14477783143041292042809 : Int) = (292933272446906925625 : Int) * 120323659947 * 120323659947 := rfl
  have hBridge37 : (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogY) = N3.frac (292933272446906925625) (14477783143041292042809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G020082F02LogY ^ 2) = (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogY) := pow_two q11EdgeS001G020082F02LogY
  have hBridge39 : (q11EdgeS001G020082F02LogY ^ 2) = N3.frac (292933272446906925625) (14477783143041292042809) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (14477783143041292042809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (14477783143041292042809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 14477783143041292042809 - (292933272446906925625 : Int) * 1) * (14477783143041292042809 : Int) = (14184849870594385117184 : Int) * 1 * 14477783143041292042809 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G020082F02LogY ^ 2)) = N3.frac (14184849870594385117184) (14477783143041292042809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1108060406697183060509684645361635916128922613412532728222718773361440187734854866560494850698171934868781374604928106475133934716465388292584027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14477783143041292042809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1085640692449793696842281051902996870387123478720808455642990072368428257267345979361873833525329346037294669789508701683519934874988502059057152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (14184849870594385117184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (10814254132790996979245537748999850188728520264418302051994264267566056849618207499805438843410713408646582425489158928394317626953125 : Int) * 14477783143041292042809 * (1085640692449793696842281051902996870387123478720808455642990072368428257267345979361873833525329346037294669789508701683519934874988502059057152 : Int) = (10814254132790996979245537748999850188728520264418302051994264267566056849618207499805438843410713408646582425489158928394317626953125 : Int) * 1108060406697183060509684645361635916128922613412532728222718773361440187734854866560494850698171934868781374604928106475133934716465388292584027 * (14184849870594385117184 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G020082F02LogY) * q11EdgeS001G020082F02LogP6) / ((1 : Rat) - (q11EdgeS001G020082F02LogY ^ 2))) = N3.frac (10814254132790996979245537748999850188728520264418302051994264267566056849618207499805438843410713408646582425489158928394317626953125) (1085640692449793696842281051902996870387123478720808455642990072368428257267345979361873833525329346037294669789508701683519934874988502059057152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1085640692449793696842281051902996870387123478720808455642990072368428257267345979361873833525329346037294669789508701683519934874988502059057152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (542820346224896848421140525951498435193561739360404227821495036184214128633672989680936916762664673018647334894754350841759967437494251029528576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (10814254132790996979245537748999850188728520264418302051994264267566056849618207499805438843410713408646582425489158928394317626953125 : Int) * (542820346224896848421140525951498435193561739360404227821495036184214128633672989680936916762664673018647334894754350841759967437494251029528576 : Int) = (10814254132790996979245537748999850188728520264418302051994264267566056849618207499805438843410713408646582425489158928394317626953125 : Int) * 1 * 1085640692449793696842281051902996870387123478720808455642990072368428257267345979361873833525329346037294669789508701683519934874988502059057152 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G020082F02LogY) * q11EdgeS001G020082F02LogP6) / ((1 : Rat) - (q11EdgeS001G020082F02LogY ^ 2)))) = N3.frac (10814254132790996979245537748999850188728520264418302051994264267566056849618207499805438843410713408646582425489158928394317626953125) (542820346224896848421140525951498435193561739360404227821495036184214128633672989680936916762664673018647334894754350841759967437494251029528576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G020082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G020082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G020082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G020082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((825666931377 : Int) * 68719476736 - (51604183211 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS001G020082F02LogUp - q11EdgeS001G020082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (825666931376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (51604183211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (825666931376 : Int) = (1 : Int) * 1099511627776 * (51604183211 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G020082F02LogUp - q11EdgeS001G020082F02LogDown) / q11EdgeS001G020082F02LogDown) = N3.frac (1) (825666931376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (19842466033406721124074698584348739127882769491324143467590982837826612382763253582281957043754331238380657508369304586623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (542820346224896848421140525951498435193561739360404227821495036184214128633672989680936916762664673018647334894754350841759967437494251029528576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (542820346224896848421140525951498435193561739360404227821495036184214128633672989680936916762664673018647334894754350841759967437494251029528576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5683476038475821319506196730329193808786988046841743344638733264199679057899075216554264400828738756963962868264915442200 : Int) * 542820346224896848421140525951498435193561739360404227821495036184214128633672989680936916762664673018647334894754350841759967437494251029528576 - (10814254132790996979245537748999850188728520264418302051994264267566056849618207499805438843410713408646582425489158928394317626953125 : Int) * 19842466033406721124074698584348739127882769491324143467590982837826612382763253582281957043754331238380657508369304586623) * (542820346224896848421140525951498435193561739360404227821495036184214128633672989680936916762664673018647334894754350841759967437494251029528576 : Int) = (-155479990540835764886978888276248773807384869445685839595917624640825896061311610059728337356370152110001782867422634820989079207996692685999525 : Int) * 19842466033406721124074698584348739127882769491324143467590982837826612382763253582281957043754331238380657508369304586623 * 542820346224896848421140525951498435193561739360404227821495036184214128633672989680936916762664673018647334894754350841759967437494251029528576 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082F02LogY) * q11EdgeS001G020082F02LogP6) / ((1 : Rat) - (q11EdgeS001G020082F02LogY ^ 2))))) = N3.frac (-155479990540835764886978888276248773807384869445685839595917624640825896061311610059728337356370152110001782867422634820989079207996692685999525) (542820346224896848421140525951498435193561739360404227821495036184214128633672989680936916762664673018647334894754350841759967437494251029528576) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G020082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (542820346224896848421140525951498435193561739360404227821495036184214128633672989680936916762664673018647334894754350841759967437494251029528576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (51767382261743244974245121569776385802608655868568823606633666628285801757209109275907222439066378881325467576480326732803341621159958937600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-155479990540835764886978888276248773807384869445685839595917624640825896061311610059728337356370152110001782867422634820989079207996692685999525 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 542820346224896848421140525951498435193561739360404227821495036184214128633672989680936916762664673018647334894754350841759967437494251029528576) * (51767382261743244974245121569776385802608655868568823606633666628285801757209109275907222439066378881325467576480326732803341621159958937600000000000000000000 : Int) = (164584347929093098650621492361942235038424973265491617530735757738410378668796899364628752609610265221417129187665777904007138222164100266342872230388512273771 : Int) * 542820346224896848421140525951498435193561739360404227821495036184214128633672989680936916762664673018647334894754350841759967437494251029528576 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082F02LogY) * q11EdgeS001G020082F02LogP6) / ((1 : Rat) - (q11EdgeS001G020082F02LogY ^ 2))))) + ((q11EdgeS001G020082F02LogK : Rat) * L2.lo)) = N3.frac (164584347929093098650621492361942235038424973265491617530735757738410378668796899364628752609610265221417129187665777904007138222164100266342872230388512273771) (51767382261743244974245121569776385802608655868568823606633666628285801757209109275907222439066378881325467576480326732803341621159958937600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (19842466033406721124074698584348739127882769491324143467590982837826612382763253582281957043754331238380657508369304586623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (542820346224896848421140525951498435193561739360404227821495036184214128633672989680936916762664673018647334894754350841759967437494251029528576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (542820346224896848421140525951498435193561739360404227821495036184214128633672989680936916762664673018647334894754350841759967437494251029528576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5683476038475821319506196730329193808786988046841743344638733264199679057899075216554264400828738756963962868264915442200 : Int) * 542820346224896848421140525951498435193561739360404227821495036184214128633672989680936916762664673018647334894754350841759967437494251029528576 + (10814254132790996979245537748999850188728520264418302051994264267566056849618207499805438843410713408646582425489158928394317626953125 : Int) * 19842466033406721124074698584348739127882769491324143467590982837826612382763253582281957043754331238380657508369304586623) * (542820346224896848421140525951498435193561739360404227821495036184214128633672989680936916762664673018647334894754350841759967437494251029528576 : Int) = (-155479990519207256621396894317757698309385169068228799067081020536837367526179496360491922356759274423180356050129469970010761351208057432093275 : Int) * 19842466033406721124074698584348739127882769491324143467590982837826612382763253582281957043754331238380657508369304586623 * 542820346224896848421140525951498435193561739360404227821495036184214128633672989680936916762664673018647334894754350841759967437494251029528576 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082F02LogY) * q11EdgeS001G020082F02LogP6) / ((1 : Rat) - (q11EdgeS001G020082F02LogY ^ 2))))) = N3.frac (-155479990519207256621396894317757698309385169068228799067081020536837367526179496360491922356759274423180356050129469970010761351208057432093275) (542820346224896848421140525951498435193561739360404227821495036184214128633672989680936916762664673018647334894754350841759967437494251029528576) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (542820346224896848421140525951498435193561739360404227821495036184214128633672989680936916762664673018647334894754350841759967437494251029528576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (825666931376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (542820346224896848421140525951498435193561739360404227821495036184214128633672989680936916762664673018647334894754350841759967437494251029528576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-155479990519207256621396894317757698309385169068228799067081020536837367526179496360491922356759274423180356050129469970010761351208057432093275 : Int) * 825666931376 + (1 : Int) * 542820346224896848421140525951498435193561739360404227821495036184214128633672989680936916762664673018647334894754350841759967437494251029528576) * (542820346224896848421140525951498435193561739360404227821495036184214128633672989680936916762664673018647334894754350841759967437494251029528576 : Int) = (-155479990518549824034966104835257322282418725078413517486923054450531678013548070805815981264572329290336742984233957167744926706572391212036699 : Int) * 542820346224896848421140525951498435193561739360404227821495036184214128633672989680936916762664673018647334894754350841759967437494251029528576 * 825666931376 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082F02LogY) * q11EdgeS001G020082F02LogP6) / ((1 : Rat) - (q11EdgeS001G020082F02LogY ^ 2))))) + ((q11EdgeS001G020082F02LogUp - q11EdgeS001G020082F02LogDown) / q11EdgeS001G020082F02LogDown)) = N3.frac (-155479990518549824034966104835257322282418725078413517486923054450531678013548070805815981264572329290336742984233957167744926706572391212036699) (542820346224896848421140525951498435193561739360404227821495036184214128633672989680936916762664673018647334894754350841759967437494251029528576) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G020082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (542820346224896848421140525951498435193561739360404227821495036184214128633672989680936916762664673018647334894754350841759967437494251029528576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (51767382261743244974245121569776385802608655868568823606633666628285801757209109275907222439066378881325467576480326732803341621159958937600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-155479990518549824034966104835257322282418725078413517486923054450531678013548070805815981264572329290336742984233957167744926706572391212036699 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 542820346224896848421140525951498435193561739360404227821495036184214128633672989680936916762664673018647334894754350841759967437494251029528576) * (51767382261743244974245121569776385802608655868568823606633666628285801757209109275907222439066378881325467576480326732803341621159958937600000000000000000000 : Int) = (164584347931218451591631670467498335480078401056803817531971946520825410024356345168731977052565872422809276677881270249658515821489096568773180175371753474709 : Int) * 542820346224896848421140525951498435193561739360404227821495036184214128633672989680936916762664673018647334894754350841759967437494251029528576 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082F02LogY) * q11EdgeS001G020082F02LogP6) / ((1 : Rat) - (q11EdgeS001G020082F02LogY ^ 2))))) + ((q11EdgeS001G020082F02LogUp - q11EdgeS001G020082F02LogDown) / q11EdgeS001G020082F02LogDown)) + ((q11EdgeS001G020082F02LogK : Rat) * L2.hi)) = N3.frac (164584347931218451591631670467498335480078401056803817531971946520825410024356345168731977052565872422809276677881270249658515821489096568773180175371753474709) (51767382261743244974245121569776385802608655868568823606633666628285801757209109275907222439066378881325467576480326732803341621159958937600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (51767382261743244974245121569776385802608655868568823606633666628285801757209109275907222439066378881325467576480326732803341621159958937600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3495683891895 : Int) * 51767382261743244974245121569776385802608655868568823606633666628285801757209109275907222439066378881325467576480326732803341621159958937600000000000000000000 ≤ (164584347929093098650621492361942235038424973265491617530735757738410378668796899364628752609610265221417129187665777904007138222164100266342872230388512273771 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21873365997000572176129672652174872136573691203564403188290069810257812994915246989956756442981936687897925856987017857392661909169141817660823024907159863296 rfl
  have hInt115 : (164584347929093098650621492361942235038424973265491617530735757738410378668796899364628752609610265221417129187665777904007138222164100266342872230388512273771 : Int) * 1099511627776 < ((3495683891895 : Int)+1) * 51767382261743244974245121569776385802608655868568823606633666628285801757209109275907222439066378881325467576480326732803341621159958937600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29894016264742672798115448917601513666034964665004420418343596818027988762293862285950465996084442193427541719493308875410679711990817119939176975092840136703 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082F02LogY) * q11EdgeS001G020082F02LogP6) / ((1 : Rat) - (q11EdgeS001G020082F02LogY ^ 2))))) + ((q11EdgeS001G020082F02LogK : Rat) * L2.lo))) = N3.frac (3495683891895) 1099511627776 := root129_rdn_cert (3495683891895 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (51767382261743244974245121569776385802608655868568823606633666628285801757209109275907222439066378881325467576480326732803341621159958937600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3495683891941 : Int)-1) * 51767382261743244974245121569776385802608655868568823606633666628285801757209109275907222439066378881325467576480326732803341621159958937600000000000000000000 < (164584347931218451591631670467498335480078401056803817531971946520825410024356345168731977052565872422809276677881270249658515821489096568773180175371753474709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29191435987164382958763148301550414694937631484838481281357681698642817122494856778522277194142827299360906895786934131892092287300063011129808908676637917183 rfl
  have hInt119 : (164584347931218451591631670467498335480078401056803817531971946520825410024356345168731977052565872422809276677881270249658515821489096568773180175371753474709 : Int) * 1099511627776 ≤ (3495683891941 : Int) * 51767382261743244974245121569776385802608655868568823606633666628285801757209109275907222439066378881325467576480326732803341621159958937600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22575946274578862015481973268225971107671024383730342325275984929642984634714252497384945244923551581964560680693392600911249333859895926470191091323362082816 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082F02LogY) * q11EdgeS001G020082F02LogP6) / ((1 : Rat) - (q11EdgeS001G020082F02LogY ^ 2))))) + ((q11EdgeS001G020082F02LogUp - q11EdgeS001G020082F02LogDown) / q11EdgeS001G020082F02LogDown)) + ((q11EdgeS001G020082F02LogK : Rat) * L2.hi))) = N3.frac (3495683891941) 1099511627776 := root129_rup_cert (3495683891941 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G020082F02LogPositive.lo = N3.frac (3495683891895) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G020082F02LogPositive.hi = N3.frac (3495683891941) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3495683891895 : Int) * 1099511627776 = (3495683891895 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082F02LogY) * q11EdgeS001G020082F02LogP6) / ((1 : Rat) - (q11EdgeS001G020082F02LogY ^ 2))))) + ((q11EdgeS001G020082F02LogK : Rat) * L2.lo))) = q11EdgeS001G020082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3495683891941 : Int) * 1099511627776 = (3495683891941 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G020082F02LogY * q11EdgeS001G020082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082F02LogY) * q11EdgeS001G020082F02LogP6) / ((1 : Rat) - (q11EdgeS001G020082F02LogY ^ 2))))) + ((q11EdgeS001G020082F02LogUp - q11EdgeS001G020082F02LogDown) / q11EdgeS001G020082F02LogDown)) + ((q11EdgeS001G020082F02LogK : Rat) * L2.hi))) = q11EdgeS001G020082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G020082F02LogValue : QI := ⟨((3495683891895 : Rat) / 1099511627776), ((3495683891941 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G020082F02LogValue_exact : logI q11EdgeS001G020082F02LogArgument = q11EdgeS001G020082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G020082F02LogArgument q11EdgeS001G020082F02LogK q11EdgeS001G020082F02LogPositive q11EdgeS001G020082F02LogValue q11EdgeS001G020082F02LogK_exact q11EdgeS001G020082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082F02LogArgument = N3.frac (603345385740359681578072977189780235609399081) (25107932523135541619802086076706002025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25107932523135541619802086076706002025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25107932523135541619802086076706002024999999 rfl
  have hInt7 : (0 : Int) * 25107932523135541619802086076706002025000000 < (603345385740359681578072977189780235609399081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 603345385740359681578072977189780235609399080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G020082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G020082F02LogPositive.lo = N3.frac (3495683891895) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G020082F02LogPositive.hi = N3.frac (3495683891941) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G020082F02LogValue.lo = N3.frac (3495683891895) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G020082F02LogValue.hi = N3.frac (3495683891941) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3495683891895 : Int) * 1099511627776 = (3495683891895 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G020082F02LogPositive.lo = q11EdgeS001G020082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3495683891941 : Int) * 1099511627776 = (3495683891941 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G020082F02LogPositive.hi = q11EdgeS001G020082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G020082F02AtanMagnitude : Rat := ((24557334669388397425741 : Rat) / 531695096850000000000)
def q11EdgeS001G020082F02AtanReduced : Rat := ((531695096850000000000 : Rat) / 24557334669388397425741)
def q11EdgeS001G020082F02AtanRatio : Rat := ((531695096850000000000 : Rat) / 24557334669388397425741)
def q11EdgeS001G020082F02AtanDown : Rat := ((23805716267 : Rat) / 1099511627776)
def q11EdgeS001G020082F02AtanUp : Rat := ((5951429067 : Rat) / 274877906944)
def q11EdgeS001G020082F02AtanIndex : Nat := 0
theorem q11EdgeS001G020082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G020082F02AtanArgument = q11EdgeS001G020082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G020082F02AtanArgument = N3.frac (24557334669388397425741) (531695096850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (531695096850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531695096849999999999 rfl
  have hInt5 : (0 : Int) * 531695096850000000000 ≤ (24557334669388397425741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24557334669388397425741 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G020082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G020082F02AtanMagnitude = N3.frac (24557334669388397425741) (531695096850000000000) := rfl
  have hInt8 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24557334669388397425741 : Int) * 531695096850000000000 = (24557334669388397425741 : Int) * 531695096850000000000 := rfl
  have hBridge11 : q11EdgeS001G020082F02AtanArgument = q11EdgeS001G020082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G020082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G020082F02AtanMagnitude = q11EdgeS001G020082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G020082F02AtanMagnitude = N3.frac (24557334669388397425741) (531695096850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (531695096850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531695096849999999999 rfl
  have hInt5 : (1 : Int) * 531695096850000000000 < (24557334669388397425741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24025639572538397425740 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G020082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24557334669388397425741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24557334669388397425741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 531695096850000000000 * (24557334669388397425741 : Int) = (531695096850000000000 : Int) * 1 * (24557334669388397425741 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G020082F02AtanMagnitude) = N3.frac (531695096850000000000) (24557334669388397425741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G020082F02AtanReduced = N3.frac (531695096850000000000) (24557334669388397425741) := rfl
  have hInt14 : (24557334669388397425741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24557334669388397425741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (531695096850000000000 : Int) * 24557334669388397425741 = (531695096850000000000 : Int) * 24557334669388397425741 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G020082F02AtanMagnitude) = q11EdgeS001G020082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G020082F02AtanIndex_exact : atIdx q11EdgeS001G020082F02AtanReduced = q11EdgeS001G020082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G020082F02AtanReduced = N3.frac (531695096850000000000) (24557334669388397425741) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24557334669388397425741 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24557334669388397425740 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (531695096850000000000 : Int) * 8 < (1 : Int) * 24557334669388397425741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20303773894588397425740 rfl
  have hBridge13 : q11EdgeS001G020082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G020082F02AtanIndex]
theorem q11EdgeS001G020082F02AtanRatio_exact : (q11EdgeS001G020082F02AtanReduced - (q11EdgeS001G020082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G020082F02AtanReduced * ((q11EdgeS001G020082F02AtanIndex : Rat) / 4)) = q11EdgeS001G020082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G020082F02AtanReduced = N3.frac (531695096850000000000) (24557334669388397425741) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G020082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G020082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G020082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G020082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24557334669388397425741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24557334669388397425741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((531695096850000000000 : Int) * 1 - (0 : Int) * 24557334669388397425741) * (24557334669388397425741 : Int) = (531695096850000000000 : Int) * 24557334669388397425741 * 1 := rfl
  have hBridge16 : (q11EdgeS001G020082F02AtanReduced - ((q11EdgeS001G020082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (531695096850000000000) (24557334669388397425741) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24557334669388397425741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (531695096850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24557334669388397425741 * 1 := rfl
  have hBridge22 : (q11EdgeS001G020082F02AtanReduced * ((q11EdgeS001G020082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G020082F02AtanReduced * ((q11EdgeS001G020082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24557334669388397425741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24557334669388397425741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (531695096850000000000 : Int) * 1 * (24557334669388397425741 : Int) = (531695096850000000000 : Int) * 24557334669388397425741 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G020082F02AtanReduced - ((q11EdgeS001G020082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G020082F02AtanReduced * ((q11EdgeS001G020082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (531695096850000000000) (24557334669388397425741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G020082F02AtanRatio = N3.frac (531695096850000000000) (24557334669388397425741) := rfl
  have hInt35 : (24557334669388397425741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24557334669388397425741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (531695096850000000000 : Int) * 24557334669388397425741 = (531695096850000000000 : Int) * 24557334669388397425741 := rfl
  have hBridge38 : ((q11EdgeS001G020082F02AtanReduced - ((q11EdgeS001G020082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G020082F02AtanReduced * ((q11EdgeS001G020082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G020082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G020082F02AtanDown_exact : rdn q11EdgeS001G020082F02AtanRatio = q11EdgeS001G020082F02AtanDown := by
  have hBridge1 : q11EdgeS001G020082F02AtanRatio = N3.frac (531695096850000000000) (24557334669388397425741) := rfl
  have hInt2 : 0 < (24557334669388397425741 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (23805716267 : Int) * 24557334669388397425741 ≤ (531695096850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4839030566576551771153 rfl
  have hInt4 : (531695096850000000000 : Int) * 1099511627776 < ((23805716267 : Int)+1) * 24557334669388397425741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19718304102811845654587 rfl
  have hBridge5 : (rdn q11EdgeS001G020082F02AtanRatio) = N3.frac (23805716267) 1099511627776 := root129_rdn_cert (23805716267 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G020082F02AtanDown = N3.frac (23805716267) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23805716267 : Int) * 1099511627776 = (23805716267 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G020082F02AtanRatio) = q11EdgeS001G020082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G020082F02AtanUp_exact : rup q11EdgeS001G020082F02AtanRatio = q11EdgeS001G020082F02AtanUp := by
  have hBridge1 : q11EdgeS001G020082F02AtanRatio = N3.frac (531695096850000000000) (24557334669388397425741) := rfl
  have hInt2 : 0 < (24557334669388397425741 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((23805716268 : Int)-1) * 24557334669388397425741 < (531695096850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4839030566576551771152 rfl
  have hInt4 : (531695096850000000000 : Int) * 1099511627776 ≤ (23805716268 : Int) * 24557334669388397425741 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19718304102811845654588 rfl
  have hBridge5 : (rup q11EdgeS001G020082F02AtanRatio) = N3.frac (23805716268) 1099511627776 := root129_rup_cert (23805716268 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G020082F02AtanUp = N3.frac (5951429067) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23805716268 : Int) * 274877906944 = (5951429067 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G020082F02AtanRatio) = q11EdgeS001G020082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G020082F02AtanH0 : Rat := ((8946098105010507523139919331932200073885528711792473885078979765418839433671233543084410837058722372473192904796324083650493 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G020082F02AtanH1 : Rat := ((2466371362241841474097582308682530526814785668133153738163865368230708260324644948373460299279231323 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G020082F02AtanH2 : Rat := ((1224015181217647381423793115489568574083830429753342354563150022259532356813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G020082F02AtanH3 : Rat := ((144635928633965125746539989361856645583632719211919 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G020082F02AtanH4 : Rat := ((13293083606618056746030335 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G020082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G020082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G020082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G020082F02AtanP1 : Rat := ((566712126984908415289 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G020082F02AtanP2 : Rat := ((321162634871758960857484775335089288953521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G020082F02AtanP3 : Rat := ((182006759916252039828679827920911523992405186634176181286782569 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G020082F02AtanP4 : Rat := ((103145438037770764924149103958352689990182135890618462795044711856926290875298297441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G020082F02AtanP5 : Rat := ((58453770579175148412881313252930108668525502310973872933937971755088798884139600671440176413775073975449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G020082F02AtanP6 : Rat := ((33126460655212210232231661947342315323335703664461930934229829991102021281944531707755255470822952371491777853822219882239761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G020082F02AtanH6_exact : hsum (-q11EdgeS001G020082F02AtanDown ^ 2) 6 0 = q11EdgeS001G020082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G020082F02AtanDown = N3.frac (23805716267) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23805716267 : Int) * (23805716267 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (566712126984908415289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanDown) = N3.frac (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F02AtanDown ^ 2) = (q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanDown) := pow_two q11EdgeS001G020082F02AtanDown
  have hBridge8 : (q11EdgeS001G020082F02AtanDown ^ 2) = N3.frac (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082F02AtanDown ^ 2)) = N3.frac (-566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G020082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G020082F02AtanH5_exact : hsum (-q11EdgeS001G020082F02AtanDown ^ 2) 5 1 = q11EdgeS001G020082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G020082F02AtanDown = N3.frac (23805716267) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23805716267 : Int) * (23805716267 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (566712126984908415289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanDown) = N3.frac (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F02AtanDown ^ 2) = (q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanDown) := pow_two q11EdgeS001G020082F02AtanDown
  have hBridge8 : (q11EdgeS001G020082F02AtanDown ^ 2) = N3.frac (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082F02AtanDown ^ 2)) = N3.frac (-566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-566712126984908415289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G020082F02AtanDown ^ 2)) * q11EdgeS001G020082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G020082F02AtanDown ^ 2)) * q11EdgeS001G020082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G020082F02AtanDown ^ 2)) * q11EdgeS001G020082F02AtanH6)) = q11EdgeS001G020082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082F02AtanDown ^ 2) 5 0 q11EdgeS001G020082F02AtanH6 q11EdgeS001G020082F02AtanH5 q11EdgeS001G020082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f917b792fe590c99 : q11EdgeS001G020082F02AtanH4 = N3.frac (13293083606618056746030335) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G020082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F02AtanH4_exact : hsum (-q11EdgeS001G020082F02AtanDown ^ 2) 4 2 = q11EdgeS001G020082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G020082F02AtanDown = N3.frac (23805716267) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23805716267 : Int) * (23805716267 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (566712126984908415289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanDown) = N3.frac (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F02AtanDown ^ 2) = (q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanDown) := pow_two q11EdgeS001G020082F02AtanDown
  have hBridge8 : (q11EdgeS001G020082F02AtanDown ^ 2) = N3.frac (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082F02AtanDown ^ 2)) = N3.frac (-566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082F02AtanH4 = N3.frac (13293083606618056746030335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f917b792fe590c99
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-566712126984908415289 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-566712126984908415289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G020082F02AtanDown ^ 2)) * q11EdgeS001G020082F02AtanH5) = N3.frac (-566712126984908415289) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-566712126984908415289 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293083606618056746030335 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G020082F02AtanDown ^ 2)) * q11EdgeS001G020082F02AtanH5)) = N3.frac (13293083606618056746030335) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293083606618056746030335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293083606618056746030335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G020082F02AtanDown ^ 2)) * q11EdgeS001G020082F02AtanH5)) = q11EdgeS001G020082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082F02AtanDown ^ 2) 4 1 q11EdgeS001G020082F02AtanH5 q11EdgeS001G020082F02AtanH4 q11EdgeS001G020082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_083a5b603188f0d0 : q11EdgeS001G020082F02AtanH3 = N3.frac (144635928633965125746539989361856645583632719211919) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G020082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F02AtanH3_exact : hsum (-q11EdgeS001G020082F02AtanDown ^ 2) 3 3 = q11EdgeS001G020082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G020082F02AtanDown = N3.frac (23805716267) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23805716267 : Int) * (23805716267 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (566712126984908415289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanDown) = N3.frac (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F02AtanDown ^ 2) = (q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanDown) := pow_two q11EdgeS001G020082F02AtanDown
  have hBridge8 : (q11EdgeS001G020082F02AtanDown ^ 2) = N3.frac (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082F02AtanDown ^ 2)) = N3.frac (-566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082F02AtanH3 = N3.frac (144635928633965125746539989361856645583632719211919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_083a5b603188f0d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082F02AtanH4 = N3.frac (13293083606618056746030335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f917b792fe590c99
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-566712126984908415289 : Int) * (13293083606618056746030335 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-7533351684894736517829868150767623186371791815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082F02AtanDown ^ 2)) * q11EdgeS001G020082F02AtanH4) = N3.frac (-7533351684894736517829868150767623186371791815) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-7533351684894736517829868150767623186371791815 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144635928633965125746539989361856645583632719211919 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G020082F02AtanDown ^ 2)) * q11EdgeS001G020082F02AtanH4)) = N3.frac (144635928633965125746539989361856645583632719211919) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144635928633965125746539989361856645583632719211919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144635928633965125746539989361856645583632719211919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G020082F02AtanDown ^ 2)) * q11EdgeS001G020082F02AtanH4)) = q11EdgeS001G020082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082F02AtanDown ^ 2) 3 2 q11EdgeS001G020082F02AtanH4 q11EdgeS001G020082F02AtanH3 q11EdgeS001G020082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f0aca78a778fe994 : q11EdgeS001G020082F02AtanH2 = N3.frac (1224015181217647381423793115489568574083830429753342354563150022259532356813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G020082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F02AtanH2_exact : hsum (-q11EdgeS001G020082F02AtanDown ^ 2) 2 4 = q11EdgeS001G020082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G020082F02AtanDown = N3.frac (23805716267) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23805716267 : Int) * (23805716267 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (566712126984908415289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanDown) = N3.frac (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F02AtanDown ^ 2) = (q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanDown) := pow_two q11EdgeS001G020082F02AtanDown
  have hBridge8 : (q11EdgeS001G020082F02AtanDown ^ 2) = N3.frac (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082F02AtanDown ^ 2)) = N3.frac (-566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082F02AtanH2 = N3.frac (1224015181217647381423793115489568574083830429753342354563150022259532356813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f0aca78a778fe994
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082F02AtanH3 = N3.frac (144635928633965125746539989361856645583632719211919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_083a5b603188f0d0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-566712126984908415289 : Int) * (144635928633965125746539989361856645583632719211919 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-81966934754591795486410505054791476923182156292316683024615047250629591 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082F02AtanDown ^ 2)) * q11EdgeS001G020082F02AtanH3) = N3.frac (-81966934754591795486410505054791476923182156292316683024615047250629591) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-81966934754591795486410505054791476923182156292316683024615047250629591 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224015181217647381423793115489568574083830429753342354563150022259532356813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G020082F02AtanDown ^ 2)) * q11EdgeS001G020082F02AtanH3)) = N3.frac (1224015181217647381423793115489568574083830429753342354563150022259532356813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224015181217647381423793115489568574083830429753342354563150022259532356813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224015181217647381423793115489568574083830429753342354563150022259532356813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G020082F02AtanDown ^ 2)) * q11EdgeS001G020082F02AtanH3)) = q11EdgeS001G020082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082F02AtanDown ^ 2) 2 3 q11EdgeS001G020082F02AtanH3 q11EdgeS001G020082F02AtanH2 q11EdgeS001G020082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0785601b13cd2522 : q11EdgeS001G020082F02AtanH1 = N3.frac (2466371362241841474097582308682530526814785668133153738163865368230708260324644948373460299279231323) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G020082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F02AtanH1_exact : hsum (-q11EdgeS001G020082F02AtanDown ^ 2) 1 5 = q11EdgeS001G020082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G020082F02AtanDown = N3.frac (23805716267) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23805716267 : Int) * (23805716267 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (566712126984908415289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanDown) = N3.frac (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F02AtanDown ^ 2) = (q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanDown) := pow_two q11EdgeS001G020082F02AtanDown
  have hBridge8 : (q11EdgeS001G020082F02AtanDown ^ 2) = N3.frac (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082F02AtanDown ^ 2)) = N3.frac (-566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082F02AtanH1 = N3.frac (2466371362241841474097582308682530526814785668133153738163865368230708260324644948373460299279231323) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0785601b13cd2522
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082F02AtanH2 = N3.frac (1224015181217647381423793115489568574083830429753342354563150022259532356813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f0aca78a778fe994
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-566712126984908415289 : Int) * (1224015181217647381423793115489568574083830429753342354563150022259532356813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-693664246809671068667761943302165551338055188780211124967688803955522951994886903060911132513957 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082F02AtanDown ^ 2)) * q11EdgeS001G020082F02AtanH2) = N3.frac (-693664246809671068667761943302165551338055188780211124967688803955522951994886903060911132513957) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-693664246809671068667761943302165551338055188780211124967688803955522951994886903060911132513957 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466371362241841474097582308682530526814785668133153738163865368230708260324644948373460299279231323 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G020082F02AtanDown ^ 2)) * q11EdgeS001G020082F02AtanH2)) = N3.frac (2466371362241841474097582308682530526814785668133153738163865368230708260324644948373460299279231323) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466371362241841474097582308682530526814785668133153738163865368230708260324644948373460299279231323 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466371362241841474097582308682530526814785668133153738163865368230708260324644948373460299279231323 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G020082F02AtanDown ^ 2)) * q11EdgeS001G020082F02AtanH2)) = q11EdgeS001G020082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082F02AtanDown ^ 2) 1 4 q11EdgeS001G020082F02AtanH2 q11EdgeS001G020082F02AtanH1 q11EdgeS001G020082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5b7492974dd76a12 : q11EdgeS001G020082F02AtanH0 = N3.frac (8946098105010507523139919331932200073885528711792473885078979765418839433671233543084410837058722372473192904796324083650493) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G020082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F02AtanH0_exact : hsum (-q11EdgeS001G020082F02AtanDown ^ 2) 0 6 = q11EdgeS001G020082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G020082F02AtanDown = N3.frac (23805716267) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23805716267 : Int) * (23805716267 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (566712126984908415289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanDown) = N3.frac (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F02AtanDown ^ 2) = (q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanDown) := pow_two q11EdgeS001G020082F02AtanDown
  have hBridge8 : (q11EdgeS001G020082F02AtanDown ^ 2) = N3.frac (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082F02AtanDown ^ 2)) = N3.frac (-566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082F02AtanH0 = N3.frac (8946098105010507523139919331932200073885528711792473885078979765418839433671233543084410837058722372473192904796324083650493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5b7492974dd76a12
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082F02AtanH1 = N3.frac (2466371362241841474097582308682530526814785668133153738163865368230708260324644948373460299279231323) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0785601b13cd2522
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-566712126984908415289 : Int) * (2466371362241841474097582308682530526814785668133153738163865368230708260324644948373460299279231323 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1397722560630740017840599058236070666901860360785586879254904994504576617121196307310312056955213452211586089245980897347 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082F02AtanDown ^ 2)) * q11EdgeS001G020082F02AtanH1) = N3.frac (-1397722560630740017840599058236070666901860360785586879254904994504576617121196307310312056955213452211586089245980897347) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1397722560630740017840599058236070666901860360785586879254904994504576617121196307310312056955213452211586089245980897347 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946098105010507523139919331932200073885528711792473885078979765418839433671233543084410837058722372473192904796324083650493 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G020082F02AtanDown ^ 2)) * q11EdgeS001G020082F02AtanH1)) = N3.frac (8946098105010507523139919331932200073885528711792473885078979765418839433671233543084410837058722372473192904796324083650493) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946098105010507523139919331932200073885528711792473885078979765418839433671233543084410837058722372473192904796324083650493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946098105010507523139919331932200073885528711792473885078979765418839433671233543084410837058722372473192904796324083650493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G020082F02AtanDown ^ 2)) * q11EdgeS001G020082F02AtanH1)) = q11EdgeS001G020082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082F02AtanDown ^ 2) 0 5 q11EdgeS001G020082F02AtanH1 q11EdgeS001G020082F02AtanH0 q11EdgeS001G020082F02AtanH1_exact hBridge33
theorem q11EdgeS001G020082F02AtanP0_exact : (q11EdgeS001G020082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G020082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G020082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G020082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ef005399a9f00e79 : q11EdgeS001G020082F02AtanP1 = N3.frac (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G020082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F02AtanP1_exact : (q11EdgeS001G020082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G020082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G020082F02AtanP1 = N3.frac (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ef005399a9f00e79
  have hBridge2 : q11EdgeS001G020082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G020082F02AtanDown = N3.frac (23805716267) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23805716267 : Int) * (23805716267 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (566712126984908415289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanDown) = N3.frac (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F02AtanDown ^ 2) = (q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanDown) := pow_two q11EdgeS001G020082F02AtanDown
  have hBridge10 : (q11EdgeS001G020082F02AtanDown ^ 2) = N3.frac (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (566712126984908415289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (566712126984908415289 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F02AtanP0 * (q11EdgeS001G020082F02AtanDown ^ 2)) = N3.frac (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (566712126984908415289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (566712126984908415289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082F02AtanP0 * (q11EdgeS001G020082F02AtanDown ^ 2)) = q11EdgeS001G020082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F02AtanDown ^ 2) 0 q11EdgeS001G020082F02AtanP0 q11EdgeS001G020082F02AtanP1 q11EdgeS001G020082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7195ddceed878f8f : q11EdgeS001G020082F02AtanP2 = N3.frac (321162634871758960857484775335089288953521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G020082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F02AtanP2_exact : (q11EdgeS001G020082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G020082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G020082F02AtanP2 = N3.frac (321162634871758960857484775335089288953521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7195ddceed878f8f
  have hBridge2 : q11EdgeS001G020082F02AtanP1 = N3.frac (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ef005399a9f00e79
  have hBridge3 : q11EdgeS001G020082F02AtanDown = N3.frac (23805716267) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23805716267 : Int) * (23805716267 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (566712126984908415289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanDown) = N3.frac (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F02AtanDown ^ 2) = (q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanDown) := pow_two q11EdgeS001G020082F02AtanDown
  have hBridge10 : (q11EdgeS001G020082F02AtanDown ^ 2) = N3.frac (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (566712126984908415289 : Int) * (566712126984908415289 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (321162634871758960857484775335089288953521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F02AtanP1 * (q11EdgeS001G020082F02AtanDown ^ 2)) = N3.frac (321162634871758960857484775335089288953521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (321162634871758960857484775335089288953521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (321162634871758960857484775335089288953521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082F02AtanP1 * (q11EdgeS001G020082F02AtanDown ^ 2)) = q11EdgeS001G020082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F02AtanDown ^ 2) 1 q11EdgeS001G020082F02AtanP1 q11EdgeS001G020082F02AtanP2 q11EdgeS001G020082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d28cff740179f19e : q11EdgeS001G020082F02AtanP3 = N3.frac (182006759916252039828679827920911523992405186634176181286782569) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G020082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F02AtanP3_exact : (q11EdgeS001G020082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G020082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G020082F02AtanP3 = N3.frac (182006759916252039828679827920911523992405186634176181286782569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d28cff740179f19e
  have hBridge2 : q11EdgeS001G020082F02AtanP2 = N3.frac (321162634871758960857484775335089288953521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7195ddceed878f8f
  have hBridge3 : q11EdgeS001G020082F02AtanDown = N3.frac (23805716267) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23805716267 : Int) * (23805716267 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (566712126984908415289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanDown) = N3.frac (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F02AtanDown ^ 2) = (q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanDown) := pow_two q11EdgeS001G020082F02AtanDown
  have hBridge10 : (q11EdgeS001G020082F02AtanDown ^ 2) = N3.frac (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (321162634871758960857484775335089288953521 : Int) * (566712126984908415289 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (182006759916252039828679827920911523992405186634176181286782569 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F02AtanP2 * (q11EdgeS001G020082F02AtanDown ^ 2)) = N3.frac (182006759916252039828679827920911523992405186634176181286782569) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (182006759916252039828679827920911523992405186634176181286782569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (182006759916252039828679827920911523992405186634176181286782569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082F02AtanP2 * (q11EdgeS001G020082F02AtanDown ^ 2)) = q11EdgeS001G020082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F02AtanDown ^ 2) 2 q11EdgeS001G020082F02AtanP2 q11EdgeS001G020082F02AtanP3 q11EdgeS001G020082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cb503fff1b1bb1d8 : q11EdgeS001G020082F02AtanP4 = N3.frac (103145438037770764924149103958352689990182135890618462795044711856926290875298297441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G020082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F02AtanP4_exact : (q11EdgeS001G020082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G020082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G020082F02AtanP4 = N3.frac (103145438037770764924149103958352689990182135890618462795044711856926290875298297441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cb503fff1b1bb1d8
  have hBridge2 : q11EdgeS001G020082F02AtanP3 = N3.frac (182006759916252039828679827920911523992405186634176181286782569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d28cff740179f19e
  have hBridge3 : q11EdgeS001G020082F02AtanDown = N3.frac (23805716267) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23805716267 : Int) * (23805716267 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (566712126984908415289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanDown) = N3.frac (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F02AtanDown ^ 2) = (q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanDown) := pow_two q11EdgeS001G020082F02AtanDown
  have hBridge10 : (q11EdgeS001G020082F02AtanDown ^ 2) = N3.frac (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (182006759916252039828679827920911523992405186634176181286782569 : Int) * (566712126984908415289 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (103145438037770764924149103958352689990182135890618462795044711856926290875298297441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F02AtanP3 * (q11EdgeS001G020082F02AtanDown ^ 2)) = N3.frac (103145438037770764924149103958352689990182135890618462795044711856926290875298297441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (103145438037770764924149103958352689990182135890618462795044711856926290875298297441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (103145438037770764924149103958352689990182135890618462795044711856926290875298297441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082F02AtanP3 * (q11EdgeS001G020082F02AtanDown ^ 2)) = q11EdgeS001G020082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F02AtanDown ^ 2) 3 q11EdgeS001G020082F02AtanP3 q11EdgeS001G020082F02AtanP4 q11EdgeS001G020082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ce0b05d5b9728c7f : q11EdgeS001G020082F02AtanP5 = N3.frac (58453770579175148412881313252930108668525502310973872933937971755088798884139600671440176413775073975449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G020082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F02AtanP5_exact : (q11EdgeS001G020082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G020082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G020082F02AtanP5 = N3.frac (58453770579175148412881313252930108668525502310973872933937971755088798884139600671440176413775073975449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ce0b05d5b9728c7f
  have hBridge2 : q11EdgeS001G020082F02AtanP4 = N3.frac (103145438037770764924149103958352689990182135890618462795044711856926290875298297441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cb503fff1b1bb1d8
  have hBridge3 : q11EdgeS001G020082F02AtanDown = N3.frac (23805716267) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23805716267 : Int) * (23805716267 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (566712126984908415289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanDown) = N3.frac (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F02AtanDown ^ 2) = (q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanDown) := pow_two q11EdgeS001G020082F02AtanDown
  have hBridge10 : (q11EdgeS001G020082F02AtanDown ^ 2) = N3.frac (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (103145438037770764924149103958352689990182135890618462795044711856926290875298297441 : Int) * (566712126984908415289 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (58453770579175148412881313252930108668525502310973872933937971755088798884139600671440176413775073975449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F02AtanP4 * (q11EdgeS001G020082F02AtanDown ^ 2)) = N3.frac (58453770579175148412881313252930108668525502310973872933937971755088798884139600671440176413775073975449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58453770579175148412881313252930108668525502310973872933937971755088798884139600671440176413775073975449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (58453770579175148412881313252930108668525502310973872933937971755088798884139600671440176413775073975449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082F02AtanP4 * (q11EdgeS001G020082F02AtanDown ^ 2)) = q11EdgeS001G020082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F02AtanDown ^ 2) 4 q11EdgeS001G020082F02AtanP4 q11EdgeS001G020082F02AtanP5 q11EdgeS001G020082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6563177e01d1c406 : q11EdgeS001G020082F02AtanP6 = N3.frac (33126460655212210232231661947342315323335703664461930934229829991102021281944531707755255470822952371491777853822219882239761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G020082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F02AtanP6_exact : (q11EdgeS001G020082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G020082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G020082F02AtanP6 = N3.frac (33126460655212210232231661947342315323335703664461930934229829991102021281944531707755255470822952371491777853822219882239761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6563177e01d1c406
  have hBridge2 : q11EdgeS001G020082F02AtanP5 = N3.frac (58453770579175148412881313252930108668525502310973872933937971755088798884139600671440176413775073975449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ce0b05d5b9728c7f
  have hBridge3 : q11EdgeS001G020082F02AtanDown = N3.frac (23805716267) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23805716267 : Int) * (23805716267 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (566712126984908415289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanDown) = N3.frac (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F02AtanDown ^ 2) = (q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanDown) := pow_two q11EdgeS001G020082F02AtanDown
  have hBridge10 : (q11EdgeS001G020082F02AtanDown ^ 2) = N3.frac (566712126984908415289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58453770579175148412881313252930108668525502310973872933937971755088798884139600671440176413775073975449 : Int) * (566712126984908415289 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (33126460655212210232231661947342315323335703664461930934229829991102021281944531707755255470822952371491777853822219882239761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F02AtanP5 * (q11EdgeS001G020082F02AtanDown ^ 2)) = N3.frac (33126460655212210232231661947342315323335703664461930934229829991102021281944531707755255470822952371491777853822219882239761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33126460655212210232231661947342315323335703664461930934229829991102021281944531707755255470822952371491777853822219882239761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (33126460655212210232231661947342315323335703664461930934229829991102021281944531707755255470822952371491777853822219882239761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082F02AtanP5 * (q11EdgeS001G020082F02AtanDown ^ 2)) = q11EdgeS001G020082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F02AtanDown ^ 2) 5 q11EdgeS001G020082F02AtanP5 q11EdgeS001G020082F02AtanP6 q11EdgeS001G020082F02AtanP5_exact hBridge19
def q11EdgeS001G020082F02AtanSeries : QI := ⟨((3347016974751279174855582244547816759560564750425134809597159550394201825972108587090215851855959325302090975751961111921066558412187529479468520039653397005773 : Rat) / (45045 * 2 ^ 520)), ((3347016974891898338310031106534786097861432782246729195476942696433861473408803010271937439657565511938424327159105935192378946879275581302020494157900250839603 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G020082F02AtanShifted : QI := ⟨((3347016974751279174855582244547816759560564750425134809597159550394201825972108587090215851855959325302090975751961111921066558412187529479468520039653397005773 : Rat) / (45045 * 2 ^ 520)), ((3347016974891898338310031106534786097861432782246729195476942696433861473408803010271937439657565511938424327159105935192378946879275581302020494157900250839603 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G020082F02AtanPositive : QI := ⟨((4568435313181496466639009941345044983403605206313478642047127718225418101830577358066278046846313577323656312328646509705555460956950470646552504613963721959350308073626468057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4568435313184178564345375734353628579153064803625607620386504881707646335699216892815867081299552536231851523718972682998548876204556007869381510312966272931052378171758280999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G020082F02AtanValue : QI := ⟨((425826707173 : Rat) / 274877906944), ((851653414347 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_e5190652049cd632 : q11EdgeS001G020082F02AtanSeries.lo = N3.frac (3347016974751279174855582244547816759560564750425134809597159550394201825972108587090215851855959325302090975751961111921066558412187529479468520039653397005773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0c8520fdd5452e04 : q11EdgeS001G020082F02AtanSeries.hi = N3.frac (3347016974891898338310031106534786097861432782246729195476942696433861473408803010271937439657565511938424327159105935192378946879275581302020494157900250839603) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F02AtanSeries_exact : atser q11EdgeS001G020082F02AtanRatio = q11EdgeS001G020082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G020082F02AtanRatio q11EdgeS001G020082F02AtanDown q11EdgeS001G020082F02AtanUp q11EdgeS001G020082F02AtanH0 q11EdgeS001G020082F02AtanP6 q11EdgeS001G020082F02AtanSeries
    q11EdgeS001G020082F02AtanDown_exact q11EdgeS001G020082F02AtanUp_exact q11EdgeS001G020082F02AtanH0_exact q11EdgeS001G020082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082F02AtanDown = N3.frac (23805716267) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G020082F02AtanUp = N3.frac (5951429067) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G020082F02AtanH0 = N3.frac (8946098105010507523139919331932200073885528711792473885078979765418839433671233543084410837058722372473192904796324083650493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5b7492974dd76a12
  have hBridge7 : q11EdgeS001G020082F02AtanP6 = N3.frac (33126460655212210232231661947342315323335703664461930934229829991102021281944531707755255470822952371491777853822219882239761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6563177e01d1c406
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (23805716267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23805716267 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G020082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (23805716267 : Int) * (8946098105010507523139919331932200073885528711792473885078979765418839433671233543084410837058722372473192904796324083650493 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (212968273184626513149537856557246147839995332750213650294197357181395109974408351886560604417879913616621921355138834559962409952669631 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanH0) = N3.frac (212968273184626513149537856557246147839995332750213650294197357181395109974408351886560604417879913616621921355138834559962409952669631) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23805716267 : Int) * (33126460655212210232231661947342315323335703664461930934229829991102021281944531707755255470822952371491777853822219882239761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (788599123287920791462461122532291853310176125426972899043225570935821853288167131867006575216510701146988043111485967976685902831892187 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanP6) = N3.frac (788599123287920791462461122532291853310176125426972899043225570935821853288167131867006575216510701146988043111485967976685902831892187) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (788599123287920791462461122532291853310176125426972899043225570935821853288167131867006575216510701146988043111485967976685902831892187 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (788599123287920791462461122532291853310176125426972899043225570935821853288167131867006575216510701146988043111485967976685902831892187 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanP6) / (13 : Rat)) = N3.frac (788599123287920791462461122532291853310176125426972899043225570935821853288167131867006575216510701146988043111485967976685902831892187) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((212968273184626513149537856557246147839995332750213650294197357181395109974408351886560604417879913616621921355138834559962409952669631 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (788599123287920791462461122532291853310176125426972899043225570935821853288167131867006575216510701146988043111485967976685902831892187 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3347016974751279174855582244547816759560564750425134809597159550394201825972108587090215851855959325302090975751961111921066558412187529479468520039653397005773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanH0) - ((q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanP6) / (13 : Rat))) = N3.frac (3347016974751279174855582244547816759560564750425134809597159550394201825972108587090215851855959325302090975751961111921066558412187529479468520039653397005773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((212968273184626513149537856557246147839995332750213650294197357181395109974408351886560604417879913616621921355138834559962409952669631 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (788599123287920791462461122532291853310176125426972899043225570935821853288167131867006575216510701146988043111485967976685902831892187 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3347016974751279174861047236472202050645399606004283592140599070943410748162478140296801097299246323525929331318211531080015185550950127237546953346278409861683 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanH0) + ((q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanP6) / (13 : Rat))) = N3.frac (3347016974751279174861047236472202050645399606004283592140599070943410748162478140296801097299246323525929331318211531080015185550950127237546953346278409861683) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5951429067 : Int) * 1099511627776 - (23805716267 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G020082F02AtanUp - q11EdgeS001G020082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3347016974751279174861047236472202050645399606004283592140599070943410748162478140296801097299246323525929331318211531080015185550950127237546953346278409861683 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3347016974891898338310031106534786097861432782246729195476942696433861473408803010271937439657565511938424327159105935192378946879275581302020494157900250839603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanH0) + ((q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G020082F02AtanUp - q11EdgeS001G020082F02AtanDown)) = N3.frac (3347016974891898338310031106534786097861432782246729195476942696433861473408803010271937439657565511938424327159105935192378946879275581302020494157900250839603) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G020082F02AtanSeries.lo = N3.frac (3347016974751279174855582244547816759560564750425134809597159550394201825972108587090215851855959325302090975751961111921066558412187529479468520039653397005773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5190652049cd632
  have hBridge52 : q11EdgeS001G020082F02AtanSeries.hi = N3.frac (3347016974891898338310031106534786097861432782246729195476942696433861473408803010271937439657565511938424327159105935192378946879275581302020494157900250839603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c8520fdd5452e04
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3347016974751279174855582244547816759560564750425134809597159550394201825972108587090215851855959325302090975751961111921066558412187529479468520039653397005773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3347016974751279174855582244547816759560564750425134809597159550394201825972108587090215851855959325302090975751961111921066558412187529479468520039653397005773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanH0) - ((q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanP6) / (13 : Rat))) = q11EdgeS001G020082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3347016974891898338310031106534786097861432782246729195476942696433861473408803010271937439657565511938424327159105935192378946879275581302020494157900250839603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3347016974891898338310031106534786097861432782246729195476942696433861473408803010271937439657565511938424327159105935192378946879275581302020494157900250839603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanH0) + ((q11EdgeS001G020082F02AtanDown * q11EdgeS001G020082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G020082F02AtanUp - q11EdgeS001G020082F02AtanDown)) = q11EdgeS001G020082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9cab2e01fe11105f : q11EdgeS001G020082F02AtanShifted.lo = N3.frac (3347016974751279174855582244547816759560564750425134809597159550394201825972108587090215851855959325302090975751961111921066558412187529479468520039653397005773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4396ca9aea4c9d2b : q11EdgeS001G020082F02AtanShifted.hi = N3.frac (3347016974891898338310031106534786097861432782246729195476942696433861473408803010271937439657565511938424327159105935192378946879275581302020494157900250839603) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F02AtanShifted_exact : atanS q11EdgeS001G020082F02AtanReduced = q11EdgeS001G020082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G020082F02AtanReduced q11EdgeS001G020082F02AtanRatio q11EdgeS001G020082F02AtanIndex q11EdgeS001G020082F02AtanSeries q11EdgeS001G020082F02AtanShifted
    q11EdgeS001G020082F02AtanIndex_exact q11EdgeS001G020082F02AtanRatio_exact q11EdgeS001G020082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082F02AtanSeries.lo = N3.frac (3347016974751279174855582244547816759560564750425134809597159550394201825972108587090215851855959325302090975751961111921066558412187529479468520039653397005773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5190652049cd632
  have hBridge5 : q11EdgeS001G020082F02AtanSeries.hi = N3.frac (3347016974891898338310031106534786097861432782246729195476942696433861473408803010271937439657565511938424327159105935192378946879275581302020494157900250839603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c8520fdd5452e04
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3347016974751279174855582244547816759560564750425134809597159550394201825972108587090215851855959325302090975751961111921066558412187529479468520039653397005773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3347016974751279174855582244547816759560564750425134809597159550394201825972108587090215851855959325302090975751961111921066558412187529479468520039653397005773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G020082F02AtanSeries.lo) = N3.frac (3347016974751279174855582244547816759560564750425134809597159550394201825972108587090215851855959325302090975751961111921066558412187529479468520039653397005773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3347016974891898338310031106534786097861432782246729195476942696433861473408803010271937439657565511938424327159105935192378946879275581302020494157900250839603 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3347016974891898338310031106534786097861432782246729195476942696433861473408803010271937439657565511938424327159105935192378946879275581302020494157900250839603 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G020082F02AtanSeries.hi) = N3.frac (3347016974891898338310031106534786097861432782246729195476942696433861473408803010271937439657565511938424327159105935192378946879275581302020494157900250839603) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G020082F02AtanShifted.lo = N3.frac (3347016974751279174855582244547816759560564750425134809597159550394201825972108587090215851855959325302090975751961111921066558412187529479468520039653397005773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9cab2e01fe11105f
  have hBridge17 : q11EdgeS001G020082F02AtanShifted.hi = N3.frac (3347016974891898338310031106534786097861432782246729195476942696433861473408803010271937439657565511938424327159105935192378946879275581302020494157900250839603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4396ca9aea4c9d2b
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3347016974751279174855582244547816759560564750425134809597159550394201825972108587090215851855959325302090975751961111921066558412187529479468520039653397005773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3347016974751279174855582244547816759560564750425134809597159550394201825972108587090215851855959325302090975751961111921066558412187529479468520039653397005773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G020082F02AtanSeries.lo) = q11EdgeS001G020082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3347016974891898338310031106534786097861432782246729195476942696433861473408803010271937439657565511938424327159105935192378946879275581302020494157900250839603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3347016974891898338310031106534786097861432782246729195476942696433861473408803010271937439657565511938424327159105935192378946879275581302020494157900250839603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G020082F02AtanSeries.hi) = q11EdgeS001G020082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G020082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_db5d3f2cd9569847 : q11EdgeS001G020082F02AtanPositive.lo = N3.frac (4568435313181496466639009941345044983403605206313478642047127718225418101830577358066278046846313577323656312328646509705555460956950470646552504613963721959350308073626468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b02d2b990b067a5c : q11EdgeS001G020082F02AtanPositive.hi = N3.frac (4568435313184178564345375734353628579153064803625607620386504881707646335699216892815867081299552536231851523718972682998548876204556007869381510312966272931052378171758280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F02AtanPositive_exact : atanP q11EdgeS001G020082F02AtanMagnitude = q11EdgeS001G020082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G020082F02AtanMagnitude q11EdgeS001G020082F02AtanReduced q11EdgeS001G020082F02AtanShifted q11EdgeS001G020082F02AtanPositive
    q11EdgeS001G020082F02AtanReduced_exact q11EdgeS001G020082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082F02AtanMagnitude = N3.frac (24557334669388397425741) (531695096850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (531695096850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531695096849999999999 rfl
  have hInt7 : (1 : Int) * 531695096850000000000 < (24557334669388397425741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24025639572538397425740 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G020082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G020082F02AtanShifted.lo = N3.frac (3347016974751279174855582244547816759560564750425134809597159550394201825972108587090215851855959325302090975751961111921066558412187529479468520039653397005773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9cab2e01fe11105f
  have hBridge24 : q11EdgeS001G020082F02AtanShifted.hi = N3.frac (3347016974891898338310031106534786097861432782246729195476942696433861473408803010271937439657565511938424327159105935192378946879275581302020494157900250839603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4396ca9aea4c9d2b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3347016974891898338310031106534786097861432782246729195476942696433861473408803010271937439657565511938424327159105935192378946879275581302020494157900250839603 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4568435313181496466639009941345044983403605206313478642047127718225418101830577358066278046846313577323656312328646509705555460956950470646552504613963721959350308073626468057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G020082F02AtanShifted.hi) = N3.frac (4568435313181496466639009941345044983403605206313478642047127718225418101830577358066278046846313577323656312328646509705555460956950470646552504613963721959350308073626468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3347016974751279174855582244547816759560564750425134809597159550394201825972108587090215851855959325302090975751961111921066558412187529479468520039653397005773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4568435313184178564345375734353628579153064803625607620386504881707646335699216892815867081299552536231851523718972682998548876204556007869381510312966272931052378171758280999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G020082F02AtanShifted.lo) = N3.frac (4568435313184178564345375734353628579153064803625607620386504881707646335699216892815867081299552536231851523718972682998548876204556007869381510312966272931052378171758280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G020082F02AtanPositive.lo = N3.frac (4568435313181496466639009941345044983403605206313478642047127718225418101830577358066278046846313577323656312328646509705555460956950470646552504613963721959350308073626468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db5d3f2cd9569847
  have hBridge46 : q11EdgeS001G020082F02AtanPositive.hi = N3.frac (4568435313184178564345375734353628579153064803625607620386504881707646335699216892815867081299552536231851523718972682998548876204556007869381510312966272931052378171758280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b02d2b990b067a5c
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4568435313181496466639009941345044983403605206313478642047127718225418101830577358066278046846313577323656312328646509705555460956950470646552504613963721959350308073626468057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4568435313181496466639009941345044983403605206313478642047127718225418101830577358066278046846313577323656312328646509705555460956950470646552504613963721959350308073626468057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G020082F02AtanShifted.hi) = q11EdgeS001G020082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4568435313184178564345375734353628579153064803625607620386504881707646335699216892815867081299552536231851523718972682998548876204556007869381510312966272931052378171758280999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4568435313184178564345375734353628579153064803625607620386504881707646335699216892815867081299552536231851523718972682998548876204556007869381510312966272931052378171758280999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G020082F02AtanShifted.lo) = q11EdgeS001G020082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G020082F02AtanValue_exact : atanI q11EdgeS001G020082F02AtanArgument = q11EdgeS001G020082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G020082F02AtanArgument q11EdgeS001G020082F02AtanMagnitude q11EdgeS001G020082F02AtanPositive q11EdgeS001G020082F02AtanValue
    q11EdgeS001G020082F02AtanMagnitude_exact q11EdgeS001G020082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082F02AtanArgument = N3.frac (24557334669388397425741) (531695096850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (531695096850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531695096849999999999 rfl
  have hInt7 : (0 : Int) * 531695096850000000000 ≤ (24557334669388397425741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24557334669388397425741 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G020082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G020082F02AtanPositive.lo = N3.frac (4568435313181496466639009941345044983403605206313478642047127718225418101830577358066278046846313577323656312328646509705555460956950470646552504613963721959350308073626468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db5d3f2cd9569847
  have hBridge10 : q11EdgeS001G020082F02AtanPositive.hi = N3.frac (4568435313184178564345375734353628579153064803625607620386504881707646335699216892815867081299552536231851523718972682998548876204556007869381510312966272931052378171758280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b02d2b990b067a5c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1703306828692 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4568435313181496466639009941345044983403605206313478642047127718225418101830577358066278046846313577323656312328646509705555460956950470646552504613963721959350308073626468057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2502432998551272974749187893436069437706310354229615956596165641476337784224131561405441003234206298128842059851918957617691136803748616935760018942101960640112748749737951232 rfl
  have hInt13 : (4568435313181496466639009941345044983403605206313478642047127718225418101830577358066278046846313577323656312328646509705555460956950470646552504613963721959350308073626468057 : Int) * 1099511627776 < ((1703306828692 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 446564600102361235945694704435914638525662465050581112249331552041469152956839745088897022942200757048391753878599910354512689618439533665983651563166877759887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G020082F02AtanPositive.lo) = N3.frac (1703306828692) 1099511627776 := root129_rdn_cert (1703306828692 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1703306828694 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4568435313184178564345375734353628579153064803625607620386504881707646335699216892815867081299552536231851523718972682998548876204556007869381510312966272931052378171758280999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2502433014878167912207134998223561874478744856937849266097098316411999458151116073632016841707091865097555143077648264189749628605238950151891866909386729145878453218101428223 rfl
  have hInt17 : (4568435313184178564345375734353628579153064803625607620386504881707646335699216892815867081299552536231851523718972682998548876204556007869381510312966272931052378171758280999 : Int) * 1099511627776 ≤ (1703306828694 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 446564583775466298487747599648422201753227962342347802748398877105807479029855232862321184469315190079678670652870603782454197816949200449851803595882109254121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G020082F02AtanPositive.hi) = N3.frac (1703306828694) 1099511627776 := root129_rup_cert (1703306828694 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G020082F02AtanValue.lo = N3.frac (425826707173) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G020082F02AtanValue.hi = N3.frac (851653414347) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1703306828692 : Int) * 274877906944 = (425826707173 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G020082F02AtanPositive.lo) = q11EdgeS001G020082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1703306828694 : Int) * 549755813888 = (851653414347 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G020082F02AtanPositive.hi) = q11EdgeS001G020082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G020082F02 : EV := ⟨⟨((26235466057 : Rat) / 8589934592), ((1679069827705 : Rat) / 549755813888)⟩, ⟨((3495683891895 : Rat) / 2199023255552), ((3495683891941 : Rat) / 2199023255552)⟩, ⟨((425826707173 : Rat) / 274877906944), ((851653414347 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G020082F02AtU_exact : edge q11EdgeS001G020082F02U q11EdgeS001G020082Y = q11EdgeS001G020082F02 := by
  refine q11Edge082_exact q11EdgeS001G020082F02U q11EdgeS001G020082Y q11EdgeS001G020082F02LogArgument q11EdgeS001G020082F02AtanArgument q11EdgeS001G020082F02LogValue q11EdgeS001G020082F02AtanValue q11EdgeS001G020082F02
    q11EdgeS001G020082F02LogArgument_exact q11EdgeS001G020082F02AtanArgument_exact q11EdgeS001G020082F02LogValue_exact q11EdgeS001G020082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082F02U = N3.frac (24557334669388397425741) (5010781627963400045000) := rfl
  have hBridge5 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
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
  have hInt17 : 0 < (5010781627963400045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5010781627963400044999 rfl
  have hInt18 : (0 : Int) * 5010781627963400045000 ≤ (24557334669388397425741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24557334669388397425741 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G020082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002156325592680009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002156325592680008 rfl
  have hInt22 : (0 : Int) * 1002156325592680009 ≤ (106339019370000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106339019370000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G020082F02LogValue.lo = N3.frac (3495683891895) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G020082F02LogValue.hi = N3.frac (3495683891941) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3495683891895 : Int) * (2199023255552 : Int) = (3495683891895 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F02LogValue.lo) = N3.frac (3495683891895) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3495683891941 : Int) * (2199023255552 : Int) = (3495683891941 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F02LogValue.hi) = N3.frac (3495683891941) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G020082F02AtanValue.lo = N3.frac (425826707173) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G020082F02AtanValue.hi = N3.frac (851653414347) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3495683891895 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1296660636343 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F02LogValue.lo) - (1 : Rat)) = N3.frac (1296660636343) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24557334669388397425741 : Int) * (1296660636343 : Int) * (11018825328384226446458843299840000 : Int) = (31842529199297174928682308148305163 : Int) * 5010781627963400045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F02LogValue.lo) - (1 : Rat))) = N3.frac (31842529199297174928682308148305163) (11018825328384226446458843299840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2152114321950044227823992832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (106339019370000000 : Int) * (425826707173 : Int) * (2152114321950044227823992832 : Int) = (353765581736976288601640625 : Int) * 1002156325592680009 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G020082Y * q11EdgeS001G020082F02AtanValue.lo) = N3.frac (353765581736976288601640625) (2152114321950044227823992832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2152114321950044227823992832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((31842529199297174928682308148305163 : Int) * 2152114321950044227823992832 + (353765581736976288601640625 : Int) * 11018825328384226446458843299840000) * (11018825328384226446458843299840000 : Int) = (33653808977790493526322708148305163 : Int) * 11018825328384226446458843299840000 * 2152114321950044227823992832 := rfl
  have hBridge57 : ((q11EdgeS001G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082F02AtanValue.lo)) = N3.frac (33653808977790493526322708148305163) (11018825328384226446458843299840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3495683891941 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1296660636389 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F02LogValue.hi) - (1 : Rat)) = N3.frac (1296660636389) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24557334669388397425741 : Int) * (1296660636389 : Int) * (11018825328384226446458843299840000 : Int) = (31842529200426812323474174429889249 : Int) * 5010781627963400045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F02LogValue.hi) - (1 : Rat))) = N3.frac (31842529200426812323474174429889249) (11018825328384226446458843299840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4304228643900088455647985664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (106339019370000000 : Int) * (851653414347 : Int) * (4304228643900088455647985664 : Int) = (707531163474783350792109375 : Int) * 1002156325592680009 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G020082Y * q11EdgeS001G020082F02AtanValue.hi) = N3.frac (707531163474783350792109375) (4304228643900088455647985664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4304228643900088455647985664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((31842529200426812323474174429889249 : Int) * 4304228643900088455647985664 + (707531163474783350792109375 : Int) * 11018825328384226446458843299840000) * (11018825328384226446458843299840000 : Int) = (33653808978922257701501974429889249 : Int) * 11018825328384226446458843299840000 * 4304228643900088455647985664 := rfl
  have hBridge77 : ((q11EdgeS001G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082F02AtanValue.hi)) = N3.frac (33653808978922257701501974429889249) (11018825328384226446458843299840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11018825328384226446458843299840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3358139655296 : Int) * 11018825328384226446458843299840000 ≤ (33653808977790493526322708148305163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5947965470564100840011813762367488 rfl
  have hInt80 : (33653808977790493526322708148305163 : Int) * 1099511627776 < ((3358139655296 : Int)+1) * 11018825328384226446458843299840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5070859857820125606447029537472511 rfl
  have hBridge81 : (rdn ((q11EdgeS001G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082F02AtanValue.lo))) = N3.frac (3358139655296) 1099511627776 := root129_rdn_cert (3358139655296 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11018825328384226446458843299840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3358139655410 : Int)-1) * 11018825328384226446458843299840000 < (33653808978922257701501974429889249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5208573873063598260031690557620223 rfl
  have hInt84 : (33653808978922257701501974429889249 : Int) * 1099511627776 ≤ (3358139655410 : Int) * 11018825328384226446458843299840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5810251455320628186427152742219776 rfl
  have hBridge85 : (rup ((q11EdgeS001G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082F02AtanValue.hi))) = N3.frac (3358139655410) 1099511627776 := root129_rup_cert (3358139655410 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G020082F02.g.lo = N3.frac (26235466057) (8589934592) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3358139655296 : Int) * 8589934592 = (26235466057 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082F02AtanValue.lo))) = q11EdgeS001G020082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G020082F02.g.hi = N3.frac (1679069827705) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3358139655410 : Int) * 549755813888 = (1679069827705 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082F02AtanValue.hi))) = q11EdgeS001G020082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G020082F02.l.lo = N3.frac (3495683891895) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3495683891895 : Int) * 2199023255552 = (3495683891895 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F02LogValue.lo) = q11EdgeS001G020082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G020082F02.l.hi = N3.frac (3495683891941) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3495683891941 : Int) * 2199023255552 = (3495683891941 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F02LogValue.hi) = q11EdgeS001G020082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G020082F02.a.lo = N3.frac (425826707173) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (425826707173 : Int) * 274877906944 = (425826707173 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G020082F02AtanValue.lo = q11EdgeS001G020082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G020082F02.a.hi = N3.frac (851653414347) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (851653414347 : Int) * 549755813888 = (851653414347 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G020082F02AtanValue.hi = q11EdgeS001G020082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G020082F02_exact : edge (q11EdgeS001G020082X + frequencyEdge 2) q11EdgeS001G020082Y = q11EdgeS001G020082F02 := by
  rw [q11EdgeS001G020082F02U_exact]
  exact q11EdgeS001G020082F02AtU_exact

end Li2Lean.P0.Q11Data
end
