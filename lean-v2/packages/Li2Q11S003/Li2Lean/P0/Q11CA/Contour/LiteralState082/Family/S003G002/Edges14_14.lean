/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G002.Coordinates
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
def q11EdgeS003G002082E0U : Rat := ((12025331116166429748409 : Rat) / 5044400025523104205000)
def q11EdgeS003G002082E0LogArgument : Rat := ((145772779322669104927571797250043483038031281 : Rat) / 25445971617497494354832848259288682025000000)
def q11EdgeS003G002082E0AtanArgument : Rat := ((12025331116166429748409 : Rat) / 1078976769550000000000)
theorem q11EdgeS003G002082E0U_exact : q11EdgeS003G002082X = q11EdgeS003G002082E0U := by
  have hBridge1 : q11EdgeS003G002082X = N3.frac (12025331116166429748409) (5044400025523104205000) := rfl
  have hBridge2 : q11EdgeS003G002082E0U = N3.frac (12025331116166429748409) (5044400025523104205000) := rfl
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12025331116166429748409 : Int) * 5044400025523104205000 = (12025331116166429748409 : Int) * 5044400025523104205000 := rfl
  have hBridge6 : q11EdgeS003G002082X = q11EdgeS003G002082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G002082E0LogArgument_exact : q11EdgeS003G002082E0U ^ 2 + q11EdgeS003G002082Y ^ 2 = q11EdgeS003G002082E0LogArgument := by
  have hBridge1 : q11EdgeS003G002082E0U = N3.frac (12025331116166429748409) (5044400025523104205000) := rfl
  have hInt2 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12025331116166429748409 : Int) * (12025331116166429748409 : Int) * (25445971617497494354832848259288682025000000 : Int) = (144608588453440551120369297250043483038031281 : Int) * 5044400025523104205000 * 5044400025523104205000 := rfl
  have hBridge6 : (q11EdgeS003G002082E0U * q11EdgeS003G002082E0U) = N3.frac (144608588453440551120369297250043483038031281) (25445971617497494354832848259288682025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082E0U ^ 2) = (q11EdgeS003G002082E0U * q11EdgeS003G002082E0U) := pow_two q11EdgeS003G002082E0U
  have hBridge8 : (q11EdgeS003G002082E0U ^ 2) = N3.frac (144608588453440551120369297250043483038031281) (25445971617497494354832848259288682025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
  have hInt10 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017838864699899774193313930371547281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (215795353910000000 : Int) * (215795353910000000 : Int) * (1017838864699899774193313930371547281 : Int) = (46567634769142152288100000000000000 : Int) * 1008880005104620841 * 1008880005104620841 := rfl
  have hBridge14 : (q11EdgeS003G002082Y * q11EdgeS003G002082Y) = N3.frac (46567634769142152288100000000000000) (1017838864699899774193313930371547281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G002082Y ^ 2) = (q11EdgeS003G002082Y * q11EdgeS003G002082Y) := pow_two q11EdgeS003G002082Y
  have hBridge16 : (q11EdgeS003G002082Y ^ 2) = N3.frac (46567634769142152288100000000000000) (1017838864699899774193313930371547281) := hBridge15.trans hBridge14
  have hInt17 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1017838864699899774193313930371547281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((144608588453440551120369297250043483038031281 : Int) * 1017838864699899774193313930371547281 + (46567634769142152288100000000000000 : Int) * 25445971617497494354832848259288682025000000) * (25445971617497494354832848259288682025000000 : Int) = (145772779322669104927571797250043483038031281 : Int) * 25445971617497494354832848259288682025000000 * 1017838864699899774193313930371547281 := rfl
  have hBridge21 : ((q11EdgeS003G002082E0U ^ 2) + (q11EdgeS003G002082Y ^ 2)) = N3.frac (145772779322669104927571797250043483038031281) (25445971617497494354832848259288682025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G002082E0LogArgument = N3.frac (145772779322669104927571797250043483038031281) (25445971617497494354832848259288682025000000) := rfl
  have hInt23 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145772779322669104927571797250043483038031281 : Int) * 25445971617497494354832848259288682025000000 = (145772779322669104927571797250043483038031281 : Int) * 25445971617497494354832848259288682025000000 := rfl
  have hBridge26 : ((q11EdgeS003G002082E0U ^ 2) + (q11EdgeS003G002082Y ^ 2)) = q11EdgeS003G002082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G002082E0AtanArgument_exact : q11EdgeS003G002082E0U / q11EdgeS003G002082Y = q11EdgeS003G002082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G002082E0U = N3.frac (12025331116166429748409) (5044400025523104205000) := rfl
  have hBridge2 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (215795353910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12025331116166429748409 : Int) * 1008880005104620841 * (1078976769550000000000 : Int) = (12025331116166429748409 : Int) * 5044400025523104205000 * (215795353910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G002082E0U / q11EdgeS003G002082Y) = N3.frac (12025331116166429748409) (1078976769550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G002082E0AtanArgument = N3.frac (12025331116166429748409) (1078976769550000000000) := rfl
  have hInt10 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12025331116166429748409 : Int) * 1078976769550000000000 = (12025331116166429748409 : Int) * 1078976769550000000000 := rfl
  have hBridge13 : (q11EdgeS003G002082E0U / q11EdgeS003G002082Y) = q11EdgeS003G002082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G002082E0LogK : Int := 3
def q11EdgeS003G002082E0LogDown : Rat := ((393674459281 : Rat) / 549755813888)
def q11EdgeS003G002082E0LogUp : Rat := ((787348918563 : Rat) / 1099511627776)
def q11EdgeS003G002082E0LogY : Rat := ((-156081354607 : Rat) / 943430273169)
theorem q11EdgeS003G002082E0LogK_exact : logRed q11EdgeS003G002082E0LogArgument = q11EdgeS003G002082E0LogK := by
  have hBridge1 : q11EdgeS003G002082E0LogArgument = N3.frac (145772779322669104927571797250043483038031281) (25445971617497494354832848259288682025000000) := rfl
  have hInt2 : (25445971617497494354832848259288682025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3325159156094697865265977501156158440984879 : Int) * 145772779322669104927571797250043483038031281 + (19048896979073774344181434399035313758412274 : Int) * 25445971617497494354832848259288682025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G002082E0LogArgument.num = (145772779322669104927571797250043483038031281 : Int) ∧ q11EdgeS003G002082E0LogArgument.den = (25445971617497494354832848259288682025000000 : Nat) := N3.canonical hInt2 (-3325159156094697865265977501156158440984879) (19048896979073774344181434399035313758412274) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 145772779322669104927571797250043483038031281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (145772779322669104927571797250043483038031281 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 145772779322669104927571797250043483038031281 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25445971617497494354832848259288682025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25445971617497494354832848259288682025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25445971617497494354832848259288682025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101783886469989977419331393037154728100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145772779322669104927571797250043483038031281 : Int) * 1 * (101783886469989977419331393037154728100000000 : Int) = (145772779322669104927571797250043483038031281 : Int) * 25445971617497494354832848259288682025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G002082E0LogArgument / pow2z (2 : Int)) = N3.frac (145772779322669104927571797250043483038031281) (101783886469989977419331393037154728100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (101783886469989977419331393037154728100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101783886469989977419331393037154728099999999 rfl
  have hInt41 : (4 : Int) * 101783886469989977419331393037154728100000000 < (145772779322669104927571797250043483038031281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30182792088047405105389819601511536714093842 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G002082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G002082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G002082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145772779322669104927571797250043483038031281 : Int) - (Nat.log2 25445971617497494354832848259288682025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G002082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G002082E0LogDown_exact : rdn (q11EdgeS003G002082E0LogArgument / pow2z q11EdgeS003G002082E0LogK) = q11EdgeS003G002082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G002082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G002082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G002082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082E0LogArgument = N3.frac (145772779322669104927571797250043483038031281) (25445971617497494354832848259288682025000000) := rfl
  have hInt10 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203567772939979954838662786074309456200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145772779322669104927571797250043483038031281 : Int) * 1 * (203567772939979954838662786074309456200000000 : Int) = (145772779322669104927571797250043483038031281 : Int) * 25445971617497494354832848259288682025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082E0LogArgument / pow2z q11EdgeS003G002082E0LogK) = N3.frac (145772779322669104927571797250043483038031281) (203567772939979954838662786074309456200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203567772939979954838662786074309456200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (787348918562 : Int) * 203567772939979954838662786074309456200000000 ≤ (145772779322669104927571797250043483038031281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131557519760665575703646811926113502316461056 rfl
  have hInt18 : (145772779322669104927571797250043483038031281 : Int) * 1099511627776 < ((787348918562 : Int)+1) * 203567772939979954838662786074309456200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72010253179314379135015974148195953883538943 rfl
  have hBridge19 : (rdn (q11EdgeS003G002082E0LogArgument / pow2z q11EdgeS003G002082E0LogK)) = N3.frac (787348918562) 1099511627776 := root129_rdn_cert (787348918562 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G002082E0LogDown = N3.frac (393674459281) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (787348918562 : Int) * 549755813888 = (393674459281 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G002082E0LogArgument / pow2z q11EdgeS003G002082E0LogK)) = q11EdgeS003G002082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G002082E0LogUp_exact : rup (q11EdgeS003G002082E0LogArgument / pow2z q11EdgeS003G002082E0LogK) = q11EdgeS003G002082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G002082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G002082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G002082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082E0LogArgument = N3.frac (145772779322669104927571797250043483038031281) (25445971617497494354832848259288682025000000) := rfl
  have hInt10 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203567772939979954838662786074309456200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145772779322669104927571797250043483038031281 : Int) * 1 * (203567772939979954838662786074309456200000000 : Int) = (145772779322669104927571797250043483038031281 : Int) * 25445971617497494354832848259288682025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082E0LogArgument / pow2z q11EdgeS003G002082E0LogK) = N3.frac (145772779322669104927571797250043483038031281) (203567772939979954838662786074309456200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203567772939979954838662786074309456200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((787348918563 : Int)-1) * 203567772939979954838662786074309456200000000 < (145772779322669104927571797250043483038031281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131557519760665575703646811926113502316461055 rfl
  have hInt18 : (145772779322669104927571797250043483038031281 : Int) * 1099511627776 ≤ (787348918563 : Int) * 203567772939979954838662786074309456200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72010253179314379135015974148195953883538944 rfl
  have hBridge19 : (rup (q11EdgeS003G002082E0LogArgument / pow2z q11EdgeS003G002082E0LogK)) = N3.frac (787348918563) 1099511627776 := root129_rup_cert (787348918563 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G002082E0LogUp = N3.frac (787348918563) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (787348918563 : Int) * 1099511627776 = (787348918563 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G002082E0LogArgument / pow2z q11EdgeS003G002082E0LogK)) = q11EdgeS003G002082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G002082E0LogY_exact : logCoordinate q11EdgeS003G002082E0LogDown = q11EdgeS003G002082E0LogY := by
  have hBridge1 : q11EdgeS003G002082E0LogDown = N3.frac (393674459281) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((393674459281 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-156081354607 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G002082E0LogDown - (1 : Rat)) = N3.frac (-156081354607) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((393674459281 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (943430273169 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G002082E0LogDown + (1 : Rat)) = N3.frac (943430273169) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (943430273169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (943430273169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-156081354607 : Int) * 549755813888 * (943430273169 : Int) = (-156081354607 : Int) * 549755813888 * (943430273169 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G002082E0LogDown - (1 : Rat)) / (q11EdgeS003G002082E0LogDown + (1 : Rat))) = N3.frac (-156081354607) (943430273169) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G002082E0LogDown = ((q11EdgeS003G002082E0LogDown - (1 : Rat)) / (q11EdgeS003G002082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G002082E0LogDown = N3.frac (-156081354607) (943430273169) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G002082E0LogY = N3.frac (-156081354607) (943430273169) := rfl
  have hInt23 : (943430273169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (943430273169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-156081354607 : Int) * 943430273169 = (-156081354607 : Int) * 943430273169 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G002082E0LogDown = q11EdgeS003G002082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G002082E0LogH0 : Rat := ((24117172036629858054705493712110412219168404336501140738093685653082282542175277733684798384662227854013354258436046346028 : Rat) / 23895509751760345968454229111867366773652622663108233921771296303771914823959093355003657840742263702938616425065827154265)
def q11EdgeS003G002082E0LogH1 : Rat := ((9098918068283737192482565178248242917495278921708291024618436519451912255318831077181287280470387 : Rat) / 26847056925213531986760488043073174590056691214248351869192388489747434219102512042288359722999865)
def q11EdgeS003G002082E0LogH2 : Rat := ((6153142238220722792910031442772709546761651427300135096752982142823587168 : Rat) / 30163175970437635933564654812708114725103977916269038239988030288464669465)
def q11EdgeS003G002082E0LogH3 : Rat := ((989328177199360801915088846456638162950285092095 : Rat) / 6777779681087706833953947261233619556229273024613)
def q11EdgeS003G002082E0LogH4 : Rat := ((123579259098181213524052 : Rat) / 1087851942627674841592019)
def q11EdgeS003G002082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G002082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G002082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G002082E0LogP1 : Rat := ((24361389255956080124449 : Rat) / 890060680331733961302561)
def q11EdgeS003G002082E0LogP2 : Rat := ((593477286480212335167255951995356415327553601 : Rat) / 792208014672589110462149679884449039039785158721)
def q11EdgeS003G002082E0LogP3 : Rat := ((14457931190513013389977704011357126556069537932274435232942798090849 : Rat) / 705113204503736943901511411206163720846586496743951543272447461288784481)
def q11EdgeS003G002082E0LogP4 : Rat := ((352215289567916022988174723761889787471221204483235350797592971611176483130692191528067201 : Rat) / 627593538511485163326868551656256029377948625787623809929172717942147812914084697092455162355841)
def q11EdgeS003G002082E0LogP5 : Rat := ((8580453771063289033049386430211610281745265658074954832744976429396753673756394851435152680966992288008515097249 : Rat) / 558596331859332762898930031186509872630840529786945728041406926581681125754887896610475118355013956692071552793746608801)
def q11EdgeS003G002082E0LogP6 : Rat := ((209031774309609040683955743199073044346116445661323410190332659640595212124628032935691261786263432576230743019007473024044519257540801 : Rat) / 497184631165528757228876851847513666043336929892985003102251451218073956522274425579977279109220225693050303236612737631512084332701958466439361)
theorem q11EdgeS003G002082E0LogH6_exact : hsum (q11EdgeS003G002082E0LogY ^ 2) 6 0 = q11EdgeS003G002082E0LogH6 := by
  have hBridge1 : q11EdgeS003G002082E0LogY = N3.frac (-156081354607) (943430273169) := rfl
  have hInt2 : (943430273169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943430273169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (890060680331733961302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-156081354607 : Int) * (-156081354607 : Int) * (890060680331733961302561 : Int) = (24361389255956080124449 : Int) * 943430273169 * 943430273169 := rfl
  have hBridge6 : (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogY) = N3.frac (24361389255956080124449) (890060680331733961302561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082E0LogY ^ 2) = (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogY) := pow_two q11EdgeS003G002082E0LogY
  have hBridge8 : (q11EdgeS003G002082E0LogY ^ 2) = N3.frac (24361389255956080124449) (890060680331733961302561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G002082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G002082E0LogH5_exact : hsum (q11EdgeS003G002082E0LogY ^ 2) 5 1 = q11EdgeS003G002082E0LogH5 := by
  have hBridge1 : q11EdgeS003G002082E0LogY = N3.frac (-156081354607) (943430273169) := rfl
  have hInt2 : (943430273169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943430273169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (890060680331733961302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-156081354607 : Int) * (-156081354607 : Int) * (890060680331733961302561 : Int) = (24361389255956080124449 : Int) * 943430273169 * 943430273169 := rfl
  have hBridge6 : (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogY) = N3.frac (24361389255956080124449) (890060680331733961302561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082E0LogY ^ 2) = (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogY) := pow_two q11EdgeS003G002082E0LogY
  have hBridge8 : (q11EdgeS003G002082E0LogY ^ 2) = N3.frac (24361389255956080124449) (890060680331733961302561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (890060680331733961302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24361389255956080124449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 890060680331733961302561 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G002082E0LogY ^ 2) * q11EdgeS003G002082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G002082E0LogY ^ 2) * q11EdgeS003G002082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G002082E0LogY ^ 2) * q11EdgeS003G002082E0LogH6)) = q11EdgeS003G002082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082E0LogY ^ 2) 5 0 q11EdgeS003G002082E0LogH6 q11EdgeS003G002082E0LogH5 q11EdgeS003G002082E0LogH6_exact hBridge32
theorem q11EdgeS003G002082E0LogH4_exact : hsum (q11EdgeS003G002082E0LogY ^ 2) 4 2 = q11EdgeS003G002082E0LogH4 := by
  have hBridge1 : q11EdgeS003G002082E0LogY = N3.frac (-156081354607) (943430273169) := rfl
  have hInt2 : (943430273169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943430273169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (890060680331733961302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-156081354607 : Int) * (-156081354607 : Int) * (890060680331733961302561 : Int) = (24361389255956080124449 : Int) * 943430273169 * 943430273169 := rfl
  have hBridge6 : (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogY) = N3.frac (24361389255956080124449) (890060680331733961302561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082E0LogY ^ 2) = (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogY) := pow_two q11EdgeS003G002082E0LogY
  have hBridge8 : (q11EdgeS003G002082E0LogY ^ 2) = N3.frac (24361389255956080124449) (890060680331733961302561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082E0LogH4 = N3.frac (123579259098181213524052) (1087851942627674841592019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (890060680331733961302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9790667483649073574328171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24361389255956080124449 : Int) * (1 : Int) * (9790667483649073574328171 : Int) = (24361389255956080124449 : Int) * 890060680331733961302561 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G002082E0LogY ^ 2) * q11EdgeS003G002082E0LogH5) = N3.frac (24361389255956080124449) (9790667483649073574328171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9790667483649073574328171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1087851942627674841592019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9790667483649073574328171 + (24361389255956080124449 : Int) * 9) * (1087851942627674841592019 : Int) = (123579259098181213524052 : Int) * 9 * 9790667483649073574328171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G002082E0LogY ^ 2) * q11EdgeS003G002082E0LogH5)) = N3.frac (123579259098181213524052) (1087851942627674841592019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1087851942627674841592019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1087851942627674841592019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (123579259098181213524052 : Int) * 1087851942627674841592019 = (123579259098181213524052 : Int) * 1087851942627674841592019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G002082E0LogY ^ 2) * q11EdgeS003G002082E0LogH5)) = q11EdgeS003G002082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082E0LogY ^ 2) 4 1 q11EdgeS003G002082E0LogH5 q11EdgeS003G002082E0LogH4 q11EdgeS003G002082E0LogH5_exact hBridge32
theorem q11EdgeS003G002082E0LogH3_exact : hsum (q11EdgeS003G002082E0LogY ^ 2) 3 3 = q11EdgeS003G002082E0LogH3 := by
  have hBridge1 : q11EdgeS003G002082E0LogY = N3.frac (-156081354607) (943430273169) := rfl
  have hInt2 : (943430273169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943430273169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (890060680331733961302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-156081354607 : Int) * (-156081354607 : Int) * (890060680331733961302561 : Int) = (24361389255956080124449 : Int) * 943430273169 * 943430273169 := rfl
  have hBridge6 : (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogY) = N3.frac (24361389255956080124449) (890060680331733961302561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082E0LogY ^ 2) = (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogY) := pow_two q11EdgeS003G002082E0LogY
  have hBridge8 : (q11EdgeS003G002082E0LogY ^ 2) = N3.frac (24361389255956080124449) (890060680331733961302561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082E0LogH3 = N3.frac (989328177199360801915088846456638162950285092095) (6777779681087706833953947261233619556229273024613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082E0LogH4 = N3.frac (123579259098181213524052) (1087851942627674841592019) := rfl
  have hInt19 : (890060680331733961302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1087851942627674841592019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (968254240155386690564849608747659936604181860659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24361389255956080124449 : Int) * (123579259098181213524052 : Int) * (968254240155386690564849608747659936604181860659 : Int) = (3010562434853444478605605386996889478014747348 : Int) * 890060680331733961302561 * 1087851942627674841592019 := rfl
  have hBridge23 : ((q11EdgeS003G002082E0LogY ^ 2) * q11EdgeS003G002082E0LogH4) = N3.frac (3010562434853444478605605386996889478014747348) (968254240155386690564849608747659936604181860659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (968254240155386690564849608747659936604181860659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6777779681087706833953947261233619556229273024613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 968254240155386690564849608747659936604181860659 + (3010562434853444478605605386996889478014747348 : Int) * 7) * (6777779681087706833953947261233619556229273024613 : Int) = (989328177199360801915088846456638162950285092095 : Int) * 7 * 968254240155386690564849608747659936604181860659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G002082E0LogY ^ 2) * q11EdgeS003G002082E0LogH4)) = N3.frac (989328177199360801915088846456638162950285092095) (6777779681087706833953947261233619556229273024613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6777779681087706833953947261233619556229273024613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6777779681087706833953947261233619556229273024613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (989328177199360801915088846456638162950285092095 : Int) * 6777779681087706833953947261233619556229273024613 = (989328177199360801915088846456638162950285092095 : Int) * 6777779681087706833953947261233619556229273024613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G002082E0LogY ^ 2) * q11EdgeS003G002082E0LogH4)) = q11EdgeS003G002082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082E0LogY ^ 2) 3 2 q11EdgeS003G002082E0LogH4 q11EdgeS003G002082E0LogH3 q11EdgeS003G002082E0LogH4_exact hBridge32
theorem q11EdgeS003G002082E0LogH2_exact : hsum (q11EdgeS003G002082E0LogY ^ 2) 2 4 = q11EdgeS003G002082E0LogH2 := by
  have hBridge1 : q11EdgeS003G002082E0LogY = N3.frac (-156081354607) (943430273169) := rfl
  have hInt2 : (943430273169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943430273169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (890060680331733961302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-156081354607 : Int) * (-156081354607 : Int) * (890060680331733961302561 : Int) = (24361389255956080124449 : Int) * 943430273169 * 943430273169 := rfl
  have hBridge6 : (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogY) = N3.frac (24361389255956080124449) (890060680331733961302561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082E0LogY ^ 2) = (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogY) := pow_two q11EdgeS003G002082E0LogY
  have hBridge8 : (q11EdgeS003G002082E0LogY ^ 2) = N3.frac (24361389255956080124449) (890060680331733961302561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082E0LogH2 = N3.frac (6153142238220722792910031442772709546761651427300135096752982142823587168) (30163175970437635933564654812708114725103977916269038239988030288464669465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082E0LogH3 = N3.frac (989328177199360801915088846456638162950285092095) (6777779681087706833953947261233619556229273024613) := rfl
  have hInt19 : (890060680331733961302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6777779681087706833953947261233619556229273024613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6032635194087527186712930962541622945020795583253807647997606057692933893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24361389255956080124449 : Int) * (989328177199360801915088846456638162950285092095 : Int) * (6032635194087527186712930962541622945020795583253807647997606057692933893 : Int) = (24101408826639121239420096046217320348171168809265489751075217026130655 : Int) * 890060680331733961302561 * 6777779681087706833953947261233619556229273024613 := rfl
  have hBridge23 : ((q11EdgeS003G002082E0LogY ^ 2) * q11EdgeS003G002082E0LogH3) = N3.frac (24101408826639121239420096046217320348171168809265489751075217026130655) (6032635194087527186712930962541622945020795583253807647997606057692933893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6032635194087527186712930962541622945020795583253807647997606057692933893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30163175970437635933564654812708114725103977916269038239988030288464669465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6032635194087527186712930962541622945020795583253807647997606057692933893 + (24101408826639121239420096046217320348171168809265489751075217026130655 : Int) * 5) * (30163175970437635933564654812708114725103977916269038239988030288464669465 : Int) = (6153142238220722792910031442772709546761651427300135096752982142823587168 : Int) * 5 * 6032635194087527186712930962541622945020795583253807647997606057692933893 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G002082E0LogY ^ 2) * q11EdgeS003G002082E0LogH3)) = N3.frac (6153142238220722792910031442772709546761651427300135096752982142823587168) (30163175970437635933564654812708114725103977916269038239988030288464669465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30163175970437635933564654812708114725103977916269038239988030288464669465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30163175970437635933564654812708114725103977916269038239988030288464669465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6153142238220722792910031442772709546761651427300135096752982142823587168 : Int) * 30163175970437635933564654812708114725103977916269038239988030288464669465 = (6153142238220722792910031442772709546761651427300135096752982142823587168 : Int) * 30163175970437635933564654812708114725103977916269038239988030288464669465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G002082E0LogY ^ 2) * q11EdgeS003G002082E0LogH3)) = q11EdgeS003G002082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082E0LogY ^ 2) 2 3 q11EdgeS003G002082E0LogH3 q11EdgeS003G002082E0LogH2 q11EdgeS003G002082E0LogH3_exact hBridge32
theorem q11EdgeS003G002082E0LogH1_exact : hsum (q11EdgeS003G002082E0LogY ^ 2) 1 5 = q11EdgeS003G002082E0LogH1 := by
  have hBridge1 : q11EdgeS003G002082E0LogY = N3.frac (-156081354607) (943430273169) := rfl
  have hInt2 : (943430273169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943430273169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (890060680331733961302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-156081354607 : Int) * (-156081354607 : Int) * (890060680331733961302561 : Int) = (24361389255956080124449 : Int) * 943430273169 * 943430273169 := rfl
  have hBridge6 : (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogY) = N3.frac (24361389255956080124449) (890060680331733961302561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082E0LogY ^ 2) = (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogY) := pow_two q11EdgeS003G002082E0LogY
  have hBridge8 : (q11EdgeS003G002082E0LogY ^ 2) = N3.frac (24361389255956080124449) (890060680331733961302561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082E0LogH1 = N3.frac (9098918068283737192482565178248242917495278921708291024618436519451912255318831077181287280470387) (26847056925213531986760488043073174590056691214248351869192388489747434219102512042288359722999865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082E0LogH2 = N3.frac (6153142238220722792910031442772709546761651427300135096752982142823587168) (30163175970437635933564654812708114725103977916269038239988030288464669465) := rfl
  have hInt19 : (890060680331733961302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30163175970437635933564654812708114725103977916269038239988030288464669465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26847056925213531986760488043073174590056691214248351869192388489747434219102512042288359722999865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24361389255956080124449 : Int) * (6153142238220722792910031442772709546761651427300135096752982142823587168 : Int) * (26847056925213531986760488043073174590056691214248351869192388489747434219102512042288359722999865 : Int) = (149899093212559863562402497223851387476381850292173734887640356202767515617993729751834039470432 : Int) * 890060680331733961302561 * 30163175970437635933564654812708114725103977916269038239988030288464669465 := rfl
  have hBridge23 : ((q11EdgeS003G002082E0LogY ^ 2) * q11EdgeS003G002082E0LogH2) = N3.frac (149899093212559863562402497223851387476381850292173734887640356202767515617993729751834039470432) (26847056925213531986760488043073174590056691214248351869192388489747434219102512042288359722999865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26847056925213531986760488043073174590056691214248351869192388489747434219102512042288359722999865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26847056925213531986760488043073174590056691214248351869192388489747434219102512042288359722999865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26847056925213531986760488043073174590056691214248351869192388489747434219102512042288359722999865 + (149899093212559863562402497223851387476381850292173734887640356202767515617993729751834039470432 : Int) * 3) * (26847056925213531986760488043073174590056691214248351869192388489747434219102512042288359722999865 : Int) = (9098918068283737192482565178248242917495278921708291024618436519451912255318831077181287280470387 : Int) * 3 * 26847056925213531986760488043073174590056691214248351869192388489747434219102512042288359722999865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G002082E0LogY ^ 2) * q11EdgeS003G002082E0LogH2)) = N3.frac (9098918068283737192482565178248242917495278921708291024618436519451912255318831077181287280470387) (26847056925213531986760488043073174590056691214248351869192388489747434219102512042288359722999865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26847056925213531986760488043073174590056691214248351869192388489747434219102512042288359722999865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26847056925213531986760488043073174590056691214248351869192388489747434219102512042288359722999865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9098918068283737192482565178248242917495278921708291024618436519451912255318831077181287280470387 : Int) * 26847056925213531986760488043073174590056691214248351869192388489747434219102512042288359722999865 = (9098918068283737192482565178248242917495278921708291024618436519451912255318831077181287280470387 : Int) * 26847056925213531986760488043073174590056691214248351869192388489747434219102512042288359722999865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G002082E0LogY ^ 2) * q11EdgeS003G002082E0LogH2)) = q11EdgeS003G002082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082E0LogY ^ 2) 1 4 q11EdgeS003G002082E0LogH2 q11EdgeS003G002082E0LogH1 q11EdgeS003G002082E0LogH2_exact hBridge32
theorem q11EdgeS003G002082E0LogH0_exact : hsum (q11EdgeS003G002082E0LogY ^ 2) 0 6 = q11EdgeS003G002082E0LogH0 := by
  have hBridge1 : q11EdgeS003G002082E0LogY = N3.frac (-156081354607) (943430273169) := rfl
  have hInt2 : (943430273169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943430273169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (890060680331733961302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-156081354607 : Int) * (-156081354607 : Int) * (890060680331733961302561 : Int) = (24361389255956080124449 : Int) * 943430273169 * 943430273169 := rfl
  have hBridge6 : (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogY) = N3.frac (24361389255956080124449) (890060680331733961302561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082E0LogY ^ 2) = (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogY) := pow_two q11EdgeS003G002082E0LogY
  have hBridge8 : (q11EdgeS003G002082E0LogY ^ 2) = N3.frac (24361389255956080124449) (890060680331733961302561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082E0LogH0 = N3.frac (24117172036629858054705493712110412219168404336501140738093685653082282542175277733684798384662227854013354258436046346028) (23895509751760345968454229111867366773652622663108233921771296303771914823959093355003657840742263702938616425065827154265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082E0LogH1 = N3.frac (9098918068283737192482565178248242917495278921708291024618436519451912255318831077181287280470387) (26847056925213531986760488043073174590056691214248351869192388489747434219102512042288359722999865) := rfl
  have hInt19 : (890060680331733961302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26847056925213531986760488043073174590056691214248351869192388489747434219102512042288359722999865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23895509751760345968454229111867366773652622663108233921771296303771914823959093355003657840742263702938616425065827154265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24361389255956080124449 : Int) * (9098918068283737192482565178248242917495278921708291024618436519451912255318831077181287280470387 : Int) * (23895509751760345968454229111867366773652622663108233921771296303771914823959093355003657840742263702938616425065827154265 : Int) = (221662284869512086251264600243045445515781673392906816322389349310367718216184378681140543919964151074737833370219191763 : Int) * 890060680331733961302561 * 26847056925213531986760488043073174590056691214248351869192388489747434219102512042288359722999865 := rfl
  have hBridge23 : ((q11EdgeS003G002082E0LogY ^ 2) * q11EdgeS003G002082E0LogH1) = N3.frac (221662284869512086251264600243045445515781673392906816322389349310367718216184378681140543919964151074737833370219191763) (23895509751760345968454229111867366773652622663108233921771296303771914823959093355003657840742263702938616425065827154265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23895509751760345968454229111867366773652622663108233921771296303771914823959093355003657840742263702938616425065827154265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23895509751760345968454229111867366773652622663108233921771296303771914823959093355003657840742263702938616425065827154265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23895509751760345968454229111867366773652622663108233921771296303771914823959093355003657840742263702938616425065827154265 + (221662284869512086251264600243045445515781673392906816322389349310367718216184378681140543919964151074737833370219191763 : Int) * 1) * (23895509751760345968454229111867366773652622663108233921771296303771914823959093355003657840742263702938616425065827154265 : Int) = (24117172036629858054705493712110412219168404336501140738093685653082282542175277733684798384662227854013354258436046346028 : Int) * 1 * 23895509751760345968454229111867366773652622663108233921771296303771914823959093355003657840742263702938616425065827154265 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G002082E0LogY ^ 2) * q11EdgeS003G002082E0LogH1)) = N3.frac (24117172036629858054705493712110412219168404336501140738093685653082282542175277733684798384662227854013354258436046346028) (23895509751760345968454229111867366773652622663108233921771296303771914823959093355003657840742263702938616425065827154265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23895509751760345968454229111867366773652622663108233921771296303771914823959093355003657840742263702938616425065827154265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23895509751760345968454229111867366773652622663108233921771296303771914823959093355003657840742263702938616425065827154265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24117172036629858054705493712110412219168404336501140738093685653082282542175277733684798384662227854013354258436046346028 : Int) * 23895509751760345968454229111867366773652622663108233921771296303771914823959093355003657840742263702938616425065827154265 = (24117172036629858054705493712110412219168404336501140738093685653082282542175277733684798384662227854013354258436046346028 : Int) * 23895509751760345968454229111867366773652622663108233921771296303771914823959093355003657840742263702938616425065827154265 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G002082E0LogY ^ 2) * q11EdgeS003G002082E0LogH1)) = q11EdgeS003G002082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082E0LogY ^ 2) 0 5 q11EdgeS003G002082E0LogH1 q11EdgeS003G002082E0LogH0 q11EdgeS003G002082E0LogH1_exact hBridge32
theorem q11EdgeS003G002082E0LogP0_exact : (q11EdgeS003G002082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G002082E0LogP0 := by
  have hBridge1 : q11EdgeS003G002082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G002082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G002082E0LogP1_exact : (q11EdgeS003G002082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G002082E0LogP1 := by
  have hBridge1 : q11EdgeS003G002082E0LogP1 = N3.frac (24361389255956080124449) (890060680331733961302561) := rfl
  have hBridge2 : q11EdgeS003G002082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G002082E0LogY = N3.frac (-156081354607) (943430273169) := rfl
  have hInt4 : (943430273169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943430273169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (890060680331733961302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-156081354607 : Int) * (-156081354607 : Int) * (890060680331733961302561 : Int) = (24361389255956080124449 : Int) * 943430273169 * 943430273169 := rfl
  have hBridge8 : (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogY) = N3.frac (24361389255956080124449) (890060680331733961302561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082E0LogY ^ 2) = (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogY) := pow_two q11EdgeS003G002082E0LogY
  have hBridge10 : (q11EdgeS003G002082E0LogY ^ 2) = N3.frac (24361389255956080124449) (890060680331733961302561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890060680331733961302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (890060680331733961302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (24361389255956080124449 : Int) * (890060680331733961302561 : Int) = (24361389255956080124449 : Int) * 1 * 890060680331733961302561 := rfl
  have hBridge15 : (q11EdgeS003G002082E0LogP0 * (q11EdgeS003G002082E0LogY ^ 2)) = N3.frac (24361389255956080124449) (890060680331733961302561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (890060680331733961302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (890060680331733961302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24361389255956080124449 : Int) * 890060680331733961302561 = (24361389255956080124449 : Int) * 890060680331733961302561 := rfl
  have hBridge19 : (q11EdgeS003G002082E0LogP0 * (q11EdgeS003G002082E0LogY ^ 2)) = q11EdgeS003G002082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082E0LogY ^ 2) 0 q11EdgeS003G002082E0LogP0 q11EdgeS003G002082E0LogP1 q11EdgeS003G002082E0LogP0_exact hBridge19
theorem q11EdgeS003G002082E0LogP2_exact : (q11EdgeS003G002082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G002082E0LogP2 := by
  have hBridge1 : q11EdgeS003G002082E0LogP2 = N3.frac (593477286480212335167255951995356415327553601) (792208014672589110462149679884449039039785158721) := rfl
  have hBridge2 : q11EdgeS003G002082E0LogP1 = N3.frac (24361389255956080124449) (890060680331733961302561) := rfl
  have hBridge3 : q11EdgeS003G002082E0LogY = N3.frac (-156081354607) (943430273169) := rfl
  have hInt4 : (943430273169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943430273169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (890060680331733961302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-156081354607 : Int) * (-156081354607 : Int) * (890060680331733961302561 : Int) = (24361389255956080124449 : Int) * 943430273169 * 943430273169 := rfl
  have hBridge8 : (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogY) = N3.frac (24361389255956080124449) (890060680331733961302561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082E0LogY ^ 2) = (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogY) := pow_two q11EdgeS003G002082E0LogY
  have hBridge10 : (q11EdgeS003G002082E0LogY ^ 2) = N3.frac (24361389255956080124449) (890060680331733961302561) := hBridge9.trans hBridge8
  have hInt11 : (890060680331733961302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890060680331733961302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (792208014672589110462149679884449039039785158721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24361389255956080124449 : Int) * (24361389255956080124449 : Int) * (792208014672589110462149679884449039039785158721 : Int) = (593477286480212335167255951995356415327553601 : Int) * 890060680331733961302561 * 890060680331733961302561 := rfl
  have hBridge15 : (q11EdgeS003G002082E0LogP1 * (q11EdgeS003G002082E0LogY ^ 2)) = N3.frac (593477286480212335167255951995356415327553601) (792208014672589110462149679884449039039785158721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (792208014672589110462149679884449039039785158721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (792208014672589110462149679884449039039785158721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (593477286480212335167255951995356415327553601 : Int) * 792208014672589110462149679884449039039785158721 = (593477286480212335167255951995356415327553601 : Int) * 792208014672589110462149679884449039039785158721 := rfl
  have hBridge19 : (q11EdgeS003G002082E0LogP1 * (q11EdgeS003G002082E0LogY ^ 2)) = q11EdgeS003G002082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082E0LogY ^ 2) 1 q11EdgeS003G002082E0LogP1 q11EdgeS003G002082E0LogP2 q11EdgeS003G002082E0LogP1_exact hBridge19
theorem q11EdgeS003G002082E0LogP3_exact : (q11EdgeS003G002082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G002082E0LogP3 := by
  have hBridge1 : q11EdgeS003G002082E0LogP3 = N3.frac (14457931190513013389977704011357126556069537932274435232942798090849) (705113204503736943901511411206163720846586496743951543272447461288784481) := rfl
  have hBridge2 : q11EdgeS003G002082E0LogP2 = N3.frac (593477286480212335167255951995356415327553601) (792208014672589110462149679884449039039785158721) := rfl
  have hBridge3 : q11EdgeS003G002082E0LogY = N3.frac (-156081354607) (943430273169) := rfl
  have hInt4 : (943430273169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943430273169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (890060680331733961302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-156081354607 : Int) * (-156081354607 : Int) * (890060680331733961302561 : Int) = (24361389255956080124449 : Int) * 943430273169 * 943430273169 := rfl
  have hBridge8 : (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogY) = N3.frac (24361389255956080124449) (890060680331733961302561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082E0LogY ^ 2) = (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogY) := pow_two q11EdgeS003G002082E0LogY
  have hBridge10 : (q11EdgeS003G002082E0LogY ^ 2) = N3.frac (24361389255956080124449) (890060680331733961302561) := hBridge9.trans hBridge8
  have hInt11 : (792208014672589110462149679884449039039785158721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890060680331733961302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (705113204503736943901511411206163720846586496743951543272447461288784481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (593477286480212335167255951995356415327553601 : Int) * (24361389255956080124449 : Int) * (705113204503736943901511411206163720846586496743951543272447461288784481 : Int) = (14457931190513013389977704011357126556069537932274435232942798090849 : Int) * 792208014672589110462149679884449039039785158721 * 890060680331733961302561 := rfl
  have hBridge15 : (q11EdgeS003G002082E0LogP2 * (q11EdgeS003G002082E0LogY ^ 2)) = N3.frac (14457931190513013389977704011357126556069537932274435232942798090849) (705113204503736943901511411206163720846586496743951543272447461288784481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (705113204503736943901511411206163720846586496743951543272447461288784481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (705113204503736943901511411206163720846586496743951543272447461288784481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14457931190513013389977704011357126556069537932274435232942798090849 : Int) * 705113204503736943901511411206163720846586496743951543272447461288784481 = (14457931190513013389977704011357126556069537932274435232942798090849 : Int) * 705113204503736943901511411206163720846586496743951543272447461288784481 := rfl
  have hBridge19 : (q11EdgeS003G002082E0LogP2 * (q11EdgeS003G002082E0LogY ^ 2)) = q11EdgeS003G002082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082E0LogY ^ 2) 2 q11EdgeS003G002082E0LogP2 q11EdgeS003G002082E0LogP3 q11EdgeS003G002082E0LogP2_exact hBridge19
theorem q11EdgeS003G002082E0LogP4_exact : (q11EdgeS003G002082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G002082E0LogP4 := by
  have hBridge1 : q11EdgeS003G002082E0LogP4 = N3.frac (352215289567916022988174723761889787471221204483235350797592971611176483130692191528067201) (627593538511485163326868551656256029377948625787623809929172717942147812914084697092455162355841) := rfl
  have hBridge2 : q11EdgeS003G002082E0LogP3 = N3.frac (14457931190513013389977704011357126556069537932274435232942798090849) (705113204503736943901511411206163720846586496743951543272447461288784481) := rfl
  have hBridge3 : q11EdgeS003G002082E0LogY = N3.frac (-156081354607) (943430273169) := rfl
  have hInt4 : (943430273169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943430273169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (890060680331733961302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-156081354607 : Int) * (-156081354607 : Int) * (890060680331733961302561 : Int) = (24361389255956080124449 : Int) * 943430273169 * 943430273169 := rfl
  have hBridge8 : (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogY) = N3.frac (24361389255956080124449) (890060680331733961302561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082E0LogY ^ 2) = (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogY) := pow_two q11EdgeS003G002082E0LogY
  have hBridge10 : (q11EdgeS003G002082E0LogY ^ 2) = N3.frac (24361389255956080124449) (890060680331733961302561) := hBridge9.trans hBridge8
  have hInt11 : (705113204503736943901511411206163720846586496743951543272447461288784481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890060680331733961302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (627593538511485163326868551656256029377948625787623809929172717942147812914084697092455162355841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14457931190513013389977704011357126556069537932274435232942798090849 : Int) * (24361389255956080124449 : Int) * (627593538511485163326868551656256029377948625787623809929172717942147812914084697092455162355841 : Int) = (352215289567916022988174723761889787471221204483235350797592971611176483130692191528067201 : Int) * 705113204503736943901511411206163720846586496743951543272447461288784481 * 890060680331733961302561 := rfl
  have hBridge15 : (q11EdgeS003G002082E0LogP3 * (q11EdgeS003G002082E0LogY ^ 2)) = N3.frac (352215289567916022988174723761889787471221204483235350797592971611176483130692191528067201) (627593538511485163326868551656256029377948625787623809929172717942147812914084697092455162355841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (627593538511485163326868551656256029377948625787623809929172717942147812914084697092455162355841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (627593538511485163326868551656256029377948625787623809929172717942147812914084697092455162355841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (352215289567916022988174723761889787471221204483235350797592971611176483130692191528067201 : Int) * 627593538511485163326868551656256029377948625787623809929172717942147812914084697092455162355841 = (352215289567916022988174723761889787471221204483235350797592971611176483130692191528067201 : Int) * 627593538511485163326868551656256029377948625787623809929172717942147812914084697092455162355841 := rfl
  have hBridge19 : (q11EdgeS003G002082E0LogP3 * (q11EdgeS003G002082E0LogY ^ 2)) = q11EdgeS003G002082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082E0LogY ^ 2) 3 q11EdgeS003G002082E0LogP3 q11EdgeS003G002082E0LogP4 q11EdgeS003G002082E0LogP3_exact hBridge19
theorem q11EdgeS003G002082E0LogP5_exact : (q11EdgeS003G002082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G002082E0LogP5 := by
  have hBridge1 : q11EdgeS003G002082E0LogP5 = N3.frac (8580453771063289033049386430211610281745265658074954832744976429396753673756394851435152680966992288008515097249) (558596331859332762898930031186509872630840529786945728041406926581681125754887896610475118355013956692071552793746608801) := rfl
  have hBridge2 : q11EdgeS003G002082E0LogP4 = N3.frac (352215289567916022988174723761889787471221204483235350797592971611176483130692191528067201) (627593538511485163326868551656256029377948625787623809929172717942147812914084697092455162355841) := rfl
  have hBridge3 : q11EdgeS003G002082E0LogY = N3.frac (-156081354607) (943430273169) := rfl
  have hInt4 : (943430273169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943430273169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (890060680331733961302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-156081354607 : Int) * (-156081354607 : Int) * (890060680331733961302561 : Int) = (24361389255956080124449 : Int) * 943430273169 * 943430273169 := rfl
  have hBridge8 : (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogY) = N3.frac (24361389255956080124449) (890060680331733961302561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082E0LogY ^ 2) = (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogY) := pow_two q11EdgeS003G002082E0LogY
  have hBridge10 : (q11EdgeS003G002082E0LogY ^ 2) = N3.frac (24361389255956080124449) (890060680331733961302561) := hBridge9.trans hBridge8
  have hInt11 : (627593538511485163326868551656256029377948625787623809929172717942147812914084697092455162355841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890060680331733961302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (558596331859332762898930031186509872630840529786945728041406926581681125754887896610475118355013956692071552793746608801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (352215289567916022988174723761889787471221204483235350797592971611176483130692191528067201 : Int) * (24361389255956080124449 : Int) * (558596331859332762898930031186509872630840529786945728041406926581681125754887896610475118355013956692071552793746608801 : Int) = (8580453771063289033049386430211610281745265658074954832744976429396753673756394851435152680966992288008515097249 : Int) * 627593538511485163326868551656256029377948625787623809929172717942147812914084697092455162355841 * 890060680331733961302561 := rfl
  have hBridge15 : (q11EdgeS003G002082E0LogP4 * (q11EdgeS003G002082E0LogY ^ 2)) = N3.frac (8580453771063289033049386430211610281745265658074954832744976429396753673756394851435152680966992288008515097249) (558596331859332762898930031186509872630840529786945728041406926581681125754887896610475118355013956692071552793746608801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (558596331859332762898930031186509872630840529786945728041406926581681125754887896610475118355013956692071552793746608801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (558596331859332762898930031186509872630840529786945728041406926581681125754887896610475118355013956692071552793746608801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8580453771063289033049386430211610281745265658074954832744976429396753673756394851435152680966992288008515097249 : Int) * 558596331859332762898930031186509872630840529786945728041406926581681125754887896610475118355013956692071552793746608801 = (8580453771063289033049386430211610281745265658074954832744976429396753673756394851435152680966992288008515097249 : Int) * 558596331859332762898930031186509872630840529786945728041406926581681125754887896610475118355013956692071552793746608801 := rfl
  have hBridge19 : (q11EdgeS003G002082E0LogP4 * (q11EdgeS003G002082E0LogY ^ 2)) = q11EdgeS003G002082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082E0LogY ^ 2) 4 q11EdgeS003G002082E0LogP4 q11EdgeS003G002082E0LogP5 q11EdgeS003G002082E0LogP4_exact hBridge19
theorem q11EdgeS003G002082E0LogP6_exact : (q11EdgeS003G002082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G002082E0LogP6 := by
  have hBridge1 : q11EdgeS003G002082E0LogP6 = N3.frac (209031774309609040683955743199073044346116445661323410190332659640595212124628032935691261786263432576230743019007473024044519257540801) (497184631165528757228876851847513666043336929892985003102251451218073956522274425579977279109220225693050303236612737631512084332701958466439361) := rfl
  have hBridge2 : q11EdgeS003G002082E0LogP5 = N3.frac (8580453771063289033049386430211610281745265658074954832744976429396753673756394851435152680966992288008515097249) (558596331859332762898930031186509872630840529786945728041406926581681125754887896610475118355013956692071552793746608801) := rfl
  have hBridge3 : q11EdgeS003G002082E0LogY = N3.frac (-156081354607) (943430273169) := rfl
  have hInt4 : (943430273169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943430273169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (890060680331733961302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-156081354607 : Int) * (-156081354607 : Int) * (890060680331733961302561 : Int) = (24361389255956080124449 : Int) * 943430273169 * 943430273169 := rfl
  have hBridge8 : (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogY) = N3.frac (24361389255956080124449) (890060680331733961302561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082E0LogY ^ 2) = (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogY) := pow_two q11EdgeS003G002082E0LogY
  have hBridge10 : (q11EdgeS003G002082E0LogY ^ 2) = N3.frac (24361389255956080124449) (890060680331733961302561) := hBridge9.trans hBridge8
  have hInt11 : (558596331859332762898930031186509872630840529786945728041406926581681125754887896610475118355013956692071552793746608801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890060680331733961302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (497184631165528757228876851847513666043336929892985003102251451218073956522274425579977279109220225693050303236612737631512084332701958466439361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8580453771063289033049386430211610281745265658074954832744976429396753673756394851435152680966992288008515097249 : Int) * (24361389255956080124449 : Int) * (497184631165528757228876851847513666043336929892985003102251451218073956522274425579977279109220225693050303236612737631512084332701958466439361 : Int) = (209031774309609040683955743199073044346116445661323410190332659640595212124628032935691261786263432576230743019007473024044519257540801 : Int) * 558596331859332762898930031186509872630840529786945728041406926581681125754887896610475118355013956692071552793746608801 * 890060680331733961302561 := rfl
  have hBridge15 : (q11EdgeS003G002082E0LogP5 * (q11EdgeS003G002082E0LogY ^ 2)) = N3.frac (209031774309609040683955743199073044346116445661323410190332659640595212124628032935691261786263432576230743019007473024044519257540801) (497184631165528757228876851847513666043336929892985003102251451218073956522274425579977279109220225693050303236612737631512084332701958466439361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (497184631165528757228876851847513666043336929892985003102251451218073956522274425579977279109220225693050303236612737631512084332701958466439361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (497184631165528757228876851847513666043336929892985003102251451218073956522274425579977279109220225693050303236612737631512084332701958466439361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (209031774309609040683955743199073044346116445661323410190332659640595212124628032935691261786263432576230743019007473024044519257540801 : Int) * 497184631165528757228876851847513666043336929892985003102251451218073956522274425579977279109220225693050303236612737631512084332701958466439361 = (209031774309609040683955743199073044346116445661323410190332659640595212124628032935691261786263432576230743019007473024044519257540801 : Int) * 497184631165528757228876851847513666043336929892985003102251451218073956522274425579977279109220225693050303236612737631512084332701958466439361 := rfl
  have hBridge19 : (q11EdgeS003G002082E0LogP5 * (q11EdgeS003G002082E0LogY ^ 2)) = q11EdgeS003G002082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082E0LogY ^ 2) 5 q11EdgeS003G002082E0LogP5 q11EdgeS003G002082E0LogP6 q11EdgeS003G002082E0LogP5_exact hBridge19
def q11EdgeS003G002082E0LogPositive : QI := ⟨((479797093799 : Rat) / 274877906944), ((1919188375513 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G002082E0LogPositive_exact : logPos q11EdgeS003G002082E0LogArgument q11EdgeS003G002082E0LogK = q11EdgeS003G002082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G002082E0LogArgument q11EdgeS003G002082E0LogK q11EdgeS003G002082E0LogDown q11EdgeS003G002082E0LogUp q11EdgeS003G002082E0LogY q11EdgeS003G002082E0LogH0 q11EdgeS003G002082E0LogP6 q11EdgeS003G002082E0LogPositive
    q11EdgeS003G002082E0LogDown_exact q11EdgeS003G002082E0LogUp_exact q11EdgeS003G002082E0LogY_exact q11EdgeS003G002082E0LogH0_exact q11EdgeS003G002082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082E0LogDown = N3.frac (393674459281) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G002082E0LogUp = N3.frac (787348918563) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G002082E0LogY = N3.frac (-156081354607) (943430273169) := rfl
  have hBridge7 : q11EdgeS003G002082E0LogH0 = N3.frac (24117172036629858054705493712110412219168404336501140738093685653082282542175277733684798384662227854013354258436046346028) (23895509751760345968454229111867366773652622663108233921771296303771914823959093355003657840742263702938616425065827154265) := rfl
  have hBridge8 : q11EdgeS003G002082E0LogP6 = N3.frac (209031774309609040683955743199073044346116445661323410190332659640595212124628032935691261786263432576230743019007473024044519257540801) (497184631165528757228876851847513666043336929892985003102251451218073956522274425579977279109220225693050303236612737631512084332701958466439361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (393674459281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393674459280 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G002082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (943430273169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 943430273168 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-156081354607 : Int) * 1 < (0 : Int) * 943430273169 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156081354606 rfl
  have hBridge16 : q11EdgeS003G002082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G002082E0LogY) = N3.frac (156081354607) (943430273169) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-156081354607) (943430273169))
  have hInt18 : (943430273169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (23895509751760345968454229111867366773652622663108233921771296303771914823959093355003657840742263702938616425065827154265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22543747292615766575640721227682342094963807990969481387429846248210777607437927989992673609685682542986812361938763530955166853415785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-156081354607 : Int) * (24117172036629858054705493712110412219168404336501140738093685653082282542175277733684798384662227854013354258436046346028 : Int) * (22543747292615766575640721227682342094963807990969481387429846248210777607437927989992673609685682542986812361938763530955166853415785 : Int) = (-3764240880767249268240563369030914019916969519895791101202414263606324124014224957099968325441765975600890974124470070965482893950996 : Int) * 943430273169 * 23895509751760345968454229111867366773652622663108233921771296303771914823959093355003657840742263702938616425065827154265 := rfl
  have hBridge22 : (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogH0) = N3.frac (-3764240880767249268240563369030914019916969519895791101202414263606324124014224957099968325441765975600890974124470070965482893950996) (22543747292615766575640721227682342094963807990969481387429846248210777607437927989992673609685682542986812361938763530955166853415785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (22543747292615766575640721227682342094963807990969481387429846248210777607437927989992673609685682542986812361938763530955166853415785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22543747292615766575640721227682342094963807990969481387429846248210777607437927989992673609685682542986812361938763530955166853415785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3764240880767249268240563369030914019916969519895791101202414263606324124014224957099968325441765975600890974124470070965482893950996 : Int) * (22543747292615766575640721227682342094963807990969481387429846248210777607437927989992673609685682542986812361938763530955166853415785 : Int) = (-7528481761534498536481126738061828039833939039791582202404828527212648248028449914199936650883531951201781948248940141930965787901992 : Int) * 1 * 22543747292615766575640721227682342094963807990969481387429846248210777607437927989992673609685682542986812361938763530955166853415785 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogH0)) = N3.frac (-7528481761534498536481126738061828039833939039791582202404828527212648248028449914199936650883531951201781948248940141930965787901992) (22543747292615766575640721227682342094963807990969481387429846248210777607437927989992673609685682542986812361938763530955166853415785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (943430273169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (497184631165528757228876851847513666043336929892985003102251451218073956522274425579977279109220225693050303236612737631512084332701958466439361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (469059032395923306288764371793560560288725999161244643413577399061594190591853990558100525686824994512174279927375839905962371784525573755854178667003805009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (156081354607 : Int) * (209031774309609040683955743199073044346116445661323410190332659640595212124628032935691261786263432576230743019007473024044519257540801 : Int) * (469059032395923306288764371793560560288725999161244643413577399061594190591853990558100525686824994512174279927375839905962371784525573755854178667003805009 : Int) = (32625962490148481286525586169748748428281237398579465810827829212657178476170453886608503057533051061447706160604795138248879247591066119651820207 : Int) * 943430273169 * 497184631165528757228876851847513666043336929892985003102251451218073956522274425579977279109220225693050303236612737631512084332701958466439361 := rfl
  have hBridge32 : ((-q11EdgeS003G002082E0LogY) * q11EdgeS003G002082E0LogP6) = N3.frac (32625962490148481286525586169748748428281237398579465810827829212657178476170453886608503057533051061447706160604795138248879247591066119651820207) (469059032395923306288764371793560560288725999161244643413577399061594190591853990558100525686824994512174279927375839905962371784525573755854178667003805009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (943430273169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (943430273169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (890060680331733961302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-156081354607 : Int) * (-156081354607 : Int) * (890060680331733961302561 : Int) = (24361389255956080124449 : Int) * 943430273169 * 943430273169 := rfl
  have hBridge37 : (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogY) = N3.frac (24361389255956080124449) (890060680331733961302561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G002082E0LogY ^ 2) = (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogY) := pow_two q11EdgeS003G002082E0LogY
  have hBridge39 : (q11EdgeS003G002082E0LogY ^ 2) = N3.frac (24361389255956080124449) (890060680331733961302561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (890060680331733961302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (890060680331733961302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 890060680331733961302561 - (24361389255956080124449 : Int) * 1) * (890060680331733961302561 : Int) = (865699291075777881178112 : Int) * 1 * 890060680331733961302561 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G002082E0LogY ^ 2)) = N3.frac (865699291075777881178112) (890060680331733961302561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (469059032395923306288764371793560560288725999161244643413577399061594190591853990558100525686824994512174279927375839905962371784525573755854178667003805009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (890060680331733961302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (456220660895274297590716953357077437708729008611396023547542809664153486294460449812333351017786283556401140225337459311532533922099198768791863118505443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (865699291075777881178112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (32625962490148481286525586169748748428281237398579465810827829212657178476170453886608503057533051061447706160604795138248879247591066119651820207 : Int) * 890060680331733961302561 * (456220660895274297590716953357077437708729008611396023547542809664153486294460449812333351017786283556401140225337459311532533922099198768791863118505443328 : Int) = (32625962490148481286525586169748748428281237398579465810827829212657178476170453886608503057533051061447706160604795138248879247591066119651820207 : Int) * 469059032395923306288764371793560560288725999161244643413577399061594190591853990558100525686824994512174279927375839905962371784525573755854178667003805009 * (865699291075777881178112 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G002082E0LogY) * q11EdgeS003G002082E0LogP6) / ((1 : Rat) - (q11EdgeS003G002082E0LogY ^ 2))) = N3.frac (32625962490148481286525586169748748428281237398579465810827829212657178476170453886608503057533051061447706160604795138248879247591066119651820207) (456220660895274297590716953357077437708729008611396023547542809664153486294460449812333351017786283556401140225337459311532533922099198768791863118505443328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (456220660895274297590716953357077437708729008611396023547542809664153486294460449812333351017786283556401140225337459311532533922099198768791863118505443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (228110330447637148795358476678538718854364504305698011773771404832076743147230224906166675508893141778200570112668729655766266961049599384395931559252721664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (32625962490148481286525586169748748428281237398579465810827829212657178476170453886608503057533051061447706160604795138248879247591066119651820207 : Int) * (228110330447637148795358476678538718854364504305698011773771404832076743147230224906166675508893141778200570112668729655766266961049599384395931559252721664 : Int) = (32625962490148481286525586169748748428281237398579465810827829212657178476170453886608503057533051061447706160604795138248879247591066119651820207 : Int) * 1 * 456220660895274297590716953357077437708729008611396023547542809664153486294460449812333351017786283556401140225337459311532533922099198768791863118505443328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G002082E0LogY) * q11EdgeS003G002082E0LogP6) / ((1 : Rat) - (q11EdgeS003G002082E0LogY ^ 2)))) = N3.frac (32625962490148481286525586169748748428281237398579465810827829212657178476170453886608503057533051061447706160604795138248879247591066119651820207) (228110330447637148795358476678538718854364504305698011773771404832076743147230224906166675508893141778200570112668729655766266961049599384395931559252721664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G002082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G002082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G002082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G002082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((787348918563 : Int) * 549755813888 - (393674459281 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G002082E0LogUp - q11EdgeS003G002082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (787348918562 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (393674459281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (787348918562 : Int) = (1 : Int) * 1099511627776 * (393674459281 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G002082E0LogUp - q11EdgeS003G002082E0LogDown) / q11EdgeS003G002082E0LogDown) = N3.frac (1) (787348918562) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (22543747292615766575640721227682342094963807990969481387429846248210777607437927989992673609685682542986812361938763530955166853415785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (228110330447637148795358476678538718854364504305698011773771404832076743147230224906166675508893141778200570112668729655766266961049599384395931559252721664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (87822477222340302286213013521237406758930334157693734532901990860349546111683636588874170070923859584607219493377460917470012780004095762992433650312297840640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7528481761534498536481126738061828039833939039791582202404828527212648248028449914199936650883531951201781948248940141930965787901992 : Int) * 228110330447637148795358476678538718854364504305698011773771404832076743147230224906166675508893141778200570112668729655766266961049599384395931559252721664 - (32625962490148481286525586169748748428281237398579465810827829212657178476170453886608503057533051061447706160604795138248879247591066119651820207 : Int) * 22543747292615766575640721227682342094963807990969481387429846248210777607437927989992673609685682542986812361938763530955166853415785) * (87822477222340302286213013521237406758930334157693734532901990860349546111683636588874170070923859584607219493377460917470012780004095762992433650312297840640 : Int) = (-29328305969829020390229436508919634420616213871435852286881122806958343168729452913537015756805778542793520952258198018099326757800341123943509011407832975663 : Int) * 22543747292615766575640721227682342094963807990969481387429846248210777607437927989992673609685682542986812361938763530955166853415785 * 228110330447637148795358476678538718854364504305698011773771404832076743147230224906166675508893141778200570112668729655766266961049599384395931559252721664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082E0LogY) * q11EdgeS003G002082E0LogP6) / ((1 : Rat) - (q11EdgeS003G002082E0LogY ^ 2))))) = N3.frac (-29328305969829020390229436508919634420616213871435852286881122806958343168729452913537015756805778542793520952258198018099326757800341123943509011407832975663) (87822477222340302286213013521237406758930334157693734532901990860349546111683636588874170070923859584607219493377460917470012780004095762992433650312297840640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G002082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (87822477222340302286213013521237406758930334157693734532901990860349546111683636588874170070923859584607219493377460917470012780004095762992433650312297840640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (8375404093011884907361317970393887210743935981530545666971396528277353869598735484015862471668611486874315213525529948946954038620385719584697117835264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-29328305969829020390229436508919634420616213871435852286881122806958343168729452913537015756805778542793520952258198018099326757800341123943509011407832975663 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 87822477222340302286213013521237406758930334157693734532901990860349546111683636588874170070923859584607219493377460917470012780004095762992433650312297840640) * (8375404093011884907361317970393887210743935981530545666971396528277353869598735484015862471668611486874315213525529948946954038620385719584697117835264000000000000000000000 : Int) = (14619197984651238703343505754594009060263075087278862873287090349120810666442125153587192984334643363446569444334116071921172955388142585422131107745521927020836197354533889 : Int) * 87822477222340302286213013521237406758930334157693734532901990860349546111683636588874170070923859584607219493377460917470012780004095762992433650312297840640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082E0LogY) * q11EdgeS003G002082E0LogP6) / ((1 : Rat) - (q11EdgeS003G002082E0LogY ^ 2))))) + ((q11EdgeS003G002082E0LogK : Rat) * L2.lo)) = N3.frac (14619197984651238703343505754594009060263075087278862873287090349120810666442125153587192984334643363446569444334116071921172955388142585422131107745521927020836197354533889) (8375404093011884907361317970393887210743935981530545666971396528277353869598735484015862471668611486874315213525529948946954038620385719584697117835264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (22543747292615766575640721227682342094963807990969481387429846248210777607437927989992673609685682542986812361938763530955166853415785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (228110330447637148795358476678538718854364504305698011773771404832076743147230224906166675508893141778200570112668729655766266961049599384395931559252721664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (87822477222340302286213013521237406758930334157693734532901990860349546111683636588874170070923859584607219493377460917470012780004095762992433650312297840640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7528481761534498536481126738061828039833939039791582202404828527212648248028449914199936650883531951201781948248940141930965787901992 : Int) * 228110330447637148795358476678538718854364504305698011773771404832076743147230224906166675508893141778200570112668729655766266961049599384395931559252721664 + (32625962490148481286525586169748748428281237398579465810827829212657178476170453886608503057533051061447706160604795138248879247591066119651820207 : Int) * 22543747292615766575640721227682342094963807990969481387429846248210777607437927989992673609685682542986812361938763530955166853415785) * (87822477222340302286213013521237406758930334157693734532901990860349546111683636588874170070923859584607219493377460917470012780004095762992433650312297840640 : Int) = (-29328305944707029272815105918294933069909677581659299489974934132620914674983425486885766264117231188493071634943464274433634501348704103298388099275931416273 : Int) * 22543747292615766575640721227682342094963807990969481387429846248210777607437927989992673609685682542986812361938763530955166853415785 * 228110330447637148795358476678538718854364504305698011773771404832076743147230224906166675508893141778200570112668729655766266961049599384395931559252721664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082E0LogY) * q11EdgeS003G002082E0LogP6) / ((1 : Rat) - (q11EdgeS003G002082E0LogY ^ 2))))) = N3.frac (-29328305944707029272815105918294933069909677581659299489974934132620914674983425486885766264117231188493071634943464274433634501348704103298388099275931416273) (87822477222340302286213013521237406758930334157693734532901990860349546111683636588874170070923859584607219493377460917470012780004095762992433650312297840640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (87822477222340302286213013521237406758930334157693734532901990860349546111683636588874170070923859584607219493377460917470012780004095762992433650312297840640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (787348918562 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (87822477222340302286213013521237406758930334157693734532901990860349546111683636588874170070923859584607219493377460917470012780004095762992433650312297840640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-29328305944707029272815105918294933069909677581659299489974934132620914674983425486885766264117231188493071634943464274433634501348704103298388099275931416273 : Int) * 787348918562 + (1 : Int) * 87822477222340302286213013521237406758930334157693734532901990860349546111683636588874170070923859584607219493377460917470012780004095762992433650312297840640) * (87822477222340302286213013521237406758930334157693734532901990860349546111683636588874170070923859584607219493377460917470012780004095762992433650312297840640 : Int) = (-29328305944595487267546669523078661547187279160850213648743121464072072811793235113119612632936022364698022613726939697245239040141514429378542185396058617553 : Int) * 87822477222340302286213013521237406758930334157693734532901990860349546111683636588874170070923859584607219493377460917470012780004095762992433650312297840640 * 787348918562 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082E0LogY) * q11EdgeS003G002082E0LogP6) / ((1 : Rat) - (q11EdgeS003G002082E0LogY ^ 2))))) + ((q11EdgeS003G002082E0LogUp - q11EdgeS003G002082E0LogDown) / q11EdgeS003G002082E0LogDown)) = N3.frac (-29328305944595487267546669523078661547187279160850213648743121464072072811793235113119612632936022364698022613726939697245239040141514429378542185396058617553) (87822477222340302286213013521237406758930334157693734532901990860349546111683636588874170070923859584607219493377460917470012780004095762992433650312297840640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G002082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (87822477222340302286213013521237406758930334157693734532901990860349546111683636588874170070923859584607219493377460917470012780004095762992433650312297840640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8375404093011884907361317970393887210743935981530545666971396528277353869598735484015862471668611486874315213525529948946954038620385719584697117835264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-29328305944595487267546669523078661547187279160850213648743121464072072811793235113119612632936022364698022613726939697245239040141514429378542185396058617553 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 87822477222340302286213013521237406758930334157693734532901990860349546111683636588874170070923859584607219493377460917470012780004095762992433650312297840640) * (8375404093011884907361317970393887210743935981530545666971396528277353869598735484015862471668611486874315213525529948946954038620385719584697117835264000000000000000000000 : Int) = (14619197987057695948497527439002959272769137952645736696301806721168173142842016413066568037950671871429025732552044948760611334307644755729040369864031853378007952282258431 : Int) * 87822477222340302286213013521237406758930334157693734532901990860349546111683636588874170070923859584607219493377460917470012780004095762992433650312297840640 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082E0LogY) * q11EdgeS003G002082E0LogP6) / ((1 : Rat) - (q11EdgeS003G002082E0LogY ^ 2))))) + ((q11EdgeS003G002082E0LogUp - q11EdgeS003G002082E0LogDown) / q11EdgeS003G002082E0LogDown)) + ((q11EdgeS003G002082E0LogK : Rat) * L2.hi)) = N3.frac (14619197987057695948497527439002959272769137952645736696301806721168173142842016413066568037950671871429025732552044948760611334307644755729040369864031853378007952282258431) (8375404093011884907361317970393887210743935981530545666971396528277353869598735484015862471668611486874315213525529948946954038620385719584697117835264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8375404093011884907361317970393887210743935981530545666971396528277353869598735484015862471668611486874315213525529948946954038620385719584697117835264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1919188375196 : Int) * 8375404093011884907361317970393887210743935981530545666971396528277353869598735484015862471668611486874315213525529948946954038620385719584697117835264000000000000000000000 ≤ (14619197984651238703343505754594009060263075087278862873287090349120810666442125153587192984334643363446569444334116071921172955388142585422131107745521927020836197354533889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6094677091826770610721263749406837197846384408068512216952624498963992052774837660155930403874452031622157063830411164896981374116364888120386601668141621945541268145700864 rfl
  have hInt115 : (14619197984651238703343505754594009060263075087278862873287090349120810666442125153587192984334643363446569444334116071921172955388142585422131107745521927020836197354533889 : Int) * 1099511627776 < ((1919188375196 : Int)+1) * 8375404093011884907361317970393887210743935981530545666971396528277353869598735484015862471668611486874315213525529948946954038620385719584697117835264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2280727001185114296640054220987050012897551573462033450018772029313361816823897823859932067794159455252158149695118784049972664504020831464310516167122378054458731854299135 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082E0LogY) * q11EdgeS003G002082E0LogP6) / ((1 : Rat) - (q11EdgeS003G002082E0LogY ^ 2))))) + ((q11EdgeS003G002082E0LogK : Rat) * L2.lo))) = N3.frac (1919188375196) 1099511627776 := root129_rdn_cert (1919188375196 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8375404093011884907361317970393887210743935981530545666971396528277353869598735484015862471668611486874315213525529948946954038620385719584697117835264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1919188375513 : Int)-1) * 8375404093011884907361317970393887210743935981530545666971396528277353869598735484015862471668611486874315213525529948946954038620385719584697117835264000000000000000000000 < (14619197987057695948497527439002959272769137952645736696301806721168173142842016413066568037950671871429025732552044948760611334307644755729040369864031853378007952282258431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5394706492718209941830993720820771971280786815731011286744063757266992279136880211710169052804345288600539190889265497088020515789053790810000714312519854138501674309779455 rfl
  have hInt119 : (14619197987057695948497527439002959272769137952645736696301806721168173142842016413066568037950671871429025732552044948760611334307644755729040369864031853378007952282258431 : Int) * 1099511627776 ≤ (1919188375513 : Int) * 8375404093011884907361317970393887210743935981530545666971396528277353869598735484015862471668611486874315213525529948946954038620385719584697117835264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2980697600293674965530324249573115239463149165799534380227332771010361590461855272305693418864266198273776022636264451858933522831331928774696403522744145861498325690220544 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082E0LogY) * q11EdgeS003G002082E0LogP6) / ((1 : Rat) - (q11EdgeS003G002082E0LogY ^ 2))))) + ((q11EdgeS003G002082E0LogUp - q11EdgeS003G002082E0LogDown) / q11EdgeS003G002082E0LogDown)) + ((q11EdgeS003G002082E0LogK : Rat) * L2.hi))) = N3.frac (1919188375513) 1099511627776 := root129_rup_cert (1919188375513 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G002082E0LogPositive.lo = N3.frac (479797093799) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G002082E0LogPositive.hi = N3.frac (1919188375513) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1919188375196 : Int) * 274877906944 = (479797093799 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082E0LogY) * q11EdgeS003G002082E0LogP6) / ((1 : Rat) - (q11EdgeS003G002082E0LogY ^ 2))))) + ((q11EdgeS003G002082E0LogK : Rat) * L2.lo))) = q11EdgeS003G002082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1919188375513 : Int) * 1099511627776 = (1919188375513 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G002082E0LogY * q11EdgeS003G002082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082E0LogY) * q11EdgeS003G002082E0LogP6) / ((1 : Rat) - (q11EdgeS003G002082E0LogY ^ 2))))) + ((q11EdgeS003G002082E0LogUp - q11EdgeS003G002082E0LogDown) / q11EdgeS003G002082E0LogDown)) + ((q11EdgeS003G002082E0LogK : Rat) * L2.hi))) = q11EdgeS003G002082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G002082E0LogValue : QI := ⟨((479797093799 : Rat) / 274877906944), ((1919188375513 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G002082E0LogValue_exact : logI q11EdgeS003G002082E0LogArgument = q11EdgeS003G002082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G002082E0LogArgument q11EdgeS003G002082E0LogK q11EdgeS003G002082E0LogPositive q11EdgeS003G002082E0LogValue q11EdgeS003G002082E0LogK_exact q11EdgeS003G002082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082E0LogArgument = N3.frac (145772779322669104927571797250043483038031281) (25445971617497494354832848259288682025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25445971617497494354832848259288682025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25445971617497494354832848259288682024999999 rfl
  have hInt7 : (0 : Int) * 25445971617497494354832848259288682025000000 < (145772779322669104927571797250043483038031281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145772779322669104927571797250043483038031280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G002082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G002082E0LogPositive.lo = N3.frac (479797093799) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G002082E0LogPositive.hi = N3.frac (1919188375513) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G002082E0LogValue.lo = N3.frac (479797093799) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G002082E0LogValue.hi = N3.frac (1919188375513) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (479797093799 : Int) * 274877906944 = (479797093799 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G002082E0LogPositive.lo = q11EdgeS003G002082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1919188375513 : Int) * 1099511627776 = (1919188375513 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G002082E0LogPositive.hi = q11EdgeS003G002082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G002082E0AtanMagnitude : Rat := ((12025331116166429748409 : Rat) / 1078976769550000000000)
def q11EdgeS003G002082E0AtanReduced : Rat := ((1078976769550000000000 : Rat) / 12025331116166429748409)
def q11EdgeS003G002082E0AtanRatio : Rat := ((1078976769550000000000 : Rat) / 12025331116166429748409)
def q11EdgeS003G002082E0AtanDown : Rat := ((24663510151 : Rat) / 274877906944)
def q11EdgeS003G002082E0AtanUp : Rat := ((98654040605 : Rat) / 1099511627776)
def q11EdgeS003G002082E0AtanIndex : Nat := 0
theorem q11EdgeS003G002082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G002082E0AtanArgument = q11EdgeS003G002082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G002082E0AtanArgument = N3.frac (12025331116166429748409) (1078976769550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt5 : (0 : Int) * 1078976769550000000000 ≤ (12025331116166429748409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12025331116166429748409 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G002082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G002082E0AtanMagnitude = N3.frac (12025331116166429748409) (1078976769550000000000) := rfl
  have hInt8 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12025331116166429748409 : Int) * 1078976769550000000000 = (12025331116166429748409 : Int) * 1078976769550000000000 := rfl
  have hBridge11 : q11EdgeS003G002082E0AtanArgument = q11EdgeS003G002082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G002082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G002082E0AtanMagnitude = q11EdgeS003G002082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G002082E0AtanMagnitude = N3.frac (12025331116166429748409) (1078976769550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt5 : (1 : Int) * 1078976769550000000000 < (12025331116166429748409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10946354346616429748408 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G002082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12025331116166429748409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12025331116166429748409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1078976769550000000000 * (12025331116166429748409 : Int) = (1078976769550000000000 : Int) * 1 * (12025331116166429748409 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G002082E0AtanMagnitude) = N3.frac (1078976769550000000000) (12025331116166429748409) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G002082E0AtanReduced = N3.frac (1078976769550000000000) (12025331116166429748409) := rfl
  have hInt14 : (12025331116166429748409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12025331116166429748409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1078976769550000000000 : Int) * 12025331116166429748409 = (1078976769550000000000 : Int) * 12025331116166429748409 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G002082E0AtanMagnitude) = q11EdgeS003G002082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G002082E0AtanIndex_exact : atIdx q11EdgeS003G002082E0AtanReduced = q11EdgeS003G002082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G002082E0AtanReduced = N3.frac (1078976769550000000000) (12025331116166429748409) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12025331116166429748409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12025331116166429748408 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1078976769550000000000 : Int) * 8 < (1 : Int) * 12025331116166429748409 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3393516959766429748408 rfl
  have hBridge13 : q11EdgeS003G002082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G002082E0AtanIndex]
theorem q11EdgeS003G002082E0AtanRatio_exact : (q11EdgeS003G002082E0AtanReduced - (q11EdgeS003G002082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G002082E0AtanReduced * ((q11EdgeS003G002082E0AtanIndex : Rat) / 4)) = q11EdgeS003G002082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G002082E0AtanReduced = N3.frac (1078976769550000000000) (12025331116166429748409) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G002082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G002082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G002082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G002082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12025331116166429748409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12025331116166429748409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1078976769550000000000 : Int) * 1 - (0 : Int) * 12025331116166429748409) * (12025331116166429748409 : Int) = (1078976769550000000000 : Int) * 12025331116166429748409 * 1 := rfl
  have hBridge16 : (q11EdgeS003G002082E0AtanReduced - ((q11EdgeS003G002082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (1078976769550000000000) (12025331116166429748409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12025331116166429748409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1078976769550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12025331116166429748409 * 1 := rfl
  have hBridge22 : (q11EdgeS003G002082E0AtanReduced * ((q11EdgeS003G002082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G002082E0AtanReduced * ((q11EdgeS003G002082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12025331116166429748409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12025331116166429748409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1078976769550000000000 : Int) * 1 * (12025331116166429748409 : Int) = (1078976769550000000000 : Int) * 12025331116166429748409 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G002082E0AtanReduced - ((q11EdgeS003G002082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G002082E0AtanReduced * ((q11EdgeS003G002082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1078976769550000000000) (12025331116166429748409) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G002082E0AtanRatio = N3.frac (1078976769550000000000) (12025331116166429748409) := rfl
  have hInt35 : (12025331116166429748409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12025331116166429748409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1078976769550000000000 : Int) * 12025331116166429748409 = (1078976769550000000000 : Int) * 12025331116166429748409 := rfl
  have hBridge38 : ((q11EdgeS003G002082E0AtanReduced - ((q11EdgeS003G002082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G002082E0AtanReduced * ((q11EdgeS003G002082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G002082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G002082E0AtanDown_exact : rdn q11EdgeS003G002082E0AtanRatio = q11EdgeS003G002082E0AtanDown := by
  have hBridge1 : q11EdgeS003G002082E0AtanRatio = N3.frac (1078976769550000000000) (12025331116166429748409) := rfl
  have hInt2 : 0 < (12025331116166429748409 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (98654040604 : Int) * 12025331116166429748409 ≤ (1078976769550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9582929799545009600964 rfl
  have hInt4 : (1078976769550000000000 : Int) * 1099511627776 < ((98654040604 : Int)+1) * 12025331116166429748409 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2442401316621420147444 rfl
  have hBridge5 : (rdn q11EdgeS003G002082E0AtanRatio) = N3.frac (98654040604) 1099511627776 := root129_rdn_cert (98654040604 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G002082E0AtanDown = N3.frac (24663510151) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (98654040604 : Int) * 274877906944 = (24663510151 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G002082E0AtanRatio) = q11EdgeS003G002082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G002082E0AtanUp_exact : rup q11EdgeS003G002082E0AtanRatio = q11EdgeS003G002082E0AtanUp := by
  have hBridge1 : q11EdgeS003G002082E0AtanRatio = N3.frac (1078976769550000000000) (12025331116166429748409) := rfl
  have hInt2 : 0 < (12025331116166429748409 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((98654040605 : Int)-1) * 12025331116166429748409 < (1078976769550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9582929799545009600963 rfl
  have hInt4 : (1078976769550000000000 : Int) * 1099511627776 ≤ (98654040605 : Int) * 12025331116166429748409 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2442401316621420147445 rfl
  have hBridge5 : (rup q11EdgeS003G002082E0AtanRatio) = N3.frac (98654040605) 1099511627776 := root129_rup_cert (98654040605 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G002082E0AtanUp = N3.frac (98654040605) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (98654040605 : Int) * 1099511627776 = (98654040605 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G002082E0AtanRatio) = q11EdgeS003G002082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G002082E0AtanH0 : Rat := ((1215744037807980680757744201005570656581000708872482027914861135732907619541621860246750747355793104298519999894312099 : Rat) / (495 * 2 ^ 380))
def q11EdgeS003G002082E0AtanH1 : Rat := ((5351946726164683053366107762331175486690504134895050011193970215545971942495247374444497546221 : Rat) / (495 * 2 ^ 304))
def q11EdgeS003G002082E0AtanH2 : Rat := ((42460512514044161853116439257784045090213861994794366032212833913753219 : Rat) / (495 * 2 ^ 228))
def q11EdgeS003G002082E0AtanH3 : Rat := ((561674400484311070337706166070178111269891100895 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G002082E0AtanH4 : Rat := ((825661902388341237225287 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G002082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G002082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G002082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G002082E0AtanP1 : Rat := ((608288732968480042801 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G002082E0AtanP2 : Rat := ((370015182656398819343405629967826791925601 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G002082E0AtanP3 : Rat := ((225076066637161549440786244649017911284396930324992577687648401 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G002082E0AtanP4 : Rat := ((136911235396248181638730119380157030133247224075410442955652964385058573009519211201 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G002082E0AtanP5 : Rat := ((83281561908333123082825051556260114157221065108899609030720417383161591014233920344247636176376238614001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G002082E0AtanP6 : Rat := ((50659235772855986315168175870812498502073077357256588272478572816598398300259867439755922278948205879680041294699077397856801 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G002082E0AtanH6_exact : hsum (-q11EdgeS003G002082E0AtanDown ^ 2) 6 0 = q11EdgeS003G002082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G002082E0AtanDown = N3.frac (24663510151) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24663510151 : Int) * (24663510151 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (608288732968480042801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanDown) = N3.frac (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082E0AtanDown ^ 2) = (q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanDown) := pow_two q11EdgeS003G002082E0AtanDown
  have hBridge8 : (q11EdgeS003G002082E0AtanDown ^ 2) = N3.frac (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082E0AtanDown ^ 2)) = N3.frac (-608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G002082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G002082E0AtanH5_exact : hsum (-q11EdgeS003G002082E0AtanDown ^ 2) 5 1 = q11EdgeS003G002082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G002082E0AtanDown = N3.frac (24663510151) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24663510151 : Int) * (24663510151 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (608288732968480042801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanDown) = N3.frac (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082E0AtanDown ^ 2) = (q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanDown) := pow_two q11EdgeS003G002082E0AtanDown
  have hBridge8 : (q11EdgeS003G002082E0AtanDown ^ 2) = N3.frac (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082E0AtanDown ^ 2)) = N3.frac (-608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-608288732968480042801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G002082E0AtanDown ^ 2)) * q11EdgeS003G002082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G002082E0AtanDown ^ 2)) * q11EdgeS003G002082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G002082E0AtanDown ^ 2)) * q11EdgeS003G002082E0AtanH6)) = q11EdgeS003G002082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082E0AtanDown ^ 2) 5 0 q11EdgeS003G002082E0AtanH6 q11EdgeS003G002082E0AtanH5 q11EdgeS003G002082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_46c809f2faa930d6 : q11EdgeS003G002082E0AtanH4 = N3.frac (825661902388341237225287) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G002082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082E0AtanH4_exact : hsum (-q11EdgeS003G002082E0AtanDown ^ 2) 4 2 = q11EdgeS003G002082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G002082E0AtanDown = N3.frac (24663510151) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24663510151 : Int) * (24663510151 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (608288732968480042801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanDown) = N3.frac (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082E0AtanDown ^ 2) = (q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanDown) := pow_two q11EdgeS003G002082E0AtanDown
  have hBridge8 : (q11EdgeS003G002082E0AtanDown ^ 2) = N3.frac (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082E0AtanDown ^ 2)) = N3.frac (-608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082E0AtanH4 = N3.frac (825661902388341237225287) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_46c809f2faa930d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-608288732968480042801 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-608288732968480042801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G002082E0AtanDown ^ 2)) * q11EdgeS003G002082E0AtanH5) = N3.frac (-608288732968480042801) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-608288732968480042801 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (825661902388341237225287 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G002082E0AtanDown ^ 2)) * q11EdgeS003G002082E0AtanH5)) = N3.frac (825661902388341237225287) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (825661902388341237225287 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (825661902388341237225287 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G002082E0AtanDown ^ 2)) * q11EdgeS003G002082E0AtanH5)) = q11EdgeS003G002082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082E0AtanDown ^ 2) 4 1 q11EdgeS003G002082E0AtanH5 q11EdgeS003G002082E0AtanH4 q11EdgeS003G002082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8a67baf64686166c : q11EdgeS003G002082E0AtanH3 = N3.frac (561674400484311070337706166070178111269891100895) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G002082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082E0AtanH3_exact : hsum (-q11EdgeS003G002082E0AtanDown ^ 2) 3 3 = q11EdgeS003G002082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G002082E0AtanDown = N3.frac (24663510151) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24663510151 : Int) * (24663510151 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (608288732968480042801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanDown) = N3.frac (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082E0AtanDown ^ 2) = (q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanDown) := pow_two q11EdgeS003G002082E0AtanDown
  have hBridge8 : (q11EdgeS003G002082E0AtanDown ^ 2) = N3.frac (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082E0AtanDown ^ 2)) = N3.frac (-608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082E0AtanH3 = N3.frac (561674400484311070337706166070178111269891100895) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8a67baf64686166c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082E0AtanH4 = N3.frac (825661902388341237225287) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_46c809f2faa930d6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-608288732968480042801 : Int) * (825661902388341237225287 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-502240832464148937339296833117423248239508887 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082E0AtanDown ^ 2)) * q11EdgeS003G002082E0AtanH4) = N3.frac (-502240832464148937339296833117423248239508887) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-502240832464148937339296833117423248239508887 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (561674400484311070337706166070178111269891100895 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G002082E0AtanDown ^ 2)) * q11EdgeS003G002082E0AtanH4)) = N3.frac (561674400484311070337706166070178111269891100895) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (561674400484311070337706166070178111269891100895 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (561674400484311070337706166070178111269891100895 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G002082E0AtanDown ^ 2)) * q11EdgeS003G002082E0AtanH4)) = q11EdgeS003G002082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082E0AtanDown ^ 2) 3 2 q11EdgeS003G002082E0AtanH4 q11EdgeS003G002082E0AtanH3 q11EdgeS003G002082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6a628f63828459cc : q11EdgeS003G002082E0AtanH2 = N3.frac (42460512514044161853116439257784045090213861994794366032212833913753219) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G002082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082E0AtanH2_exact : hsum (-q11EdgeS003G002082E0AtanDown ^ 2) 2 4 = q11EdgeS003G002082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G002082E0AtanDown = N3.frac (24663510151) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24663510151 : Int) * (24663510151 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (608288732968480042801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanDown) = N3.frac (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082E0AtanDown ^ 2) = (q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanDown) := pow_two q11EdgeS003G002082E0AtanDown
  have hBridge8 : (q11EdgeS003G002082E0AtanDown ^ 2) = N3.frac (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082E0AtanDown ^ 2)) = N3.frac (-608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082E0AtanH2 = N3.frac (42460512514044161853116439257784045090213861994794366032212833913753219) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6a628f63828459cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082E0AtanH3 = N3.frac (561674400484311070337706166070178111269891100895) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8a67baf64686166c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-608288732968480042801 : Int) * (561674400484311070337706166070178111269891100895 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-48808601344490316327222528011009979365474954101980155571056944200985 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082E0AtanDown ^ 2)) * q11EdgeS003G002082E0AtanH3) = N3.frac (-48808601344490316327222528011009979365474954101980155571056944200985) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-48808601344490316327222528011009979365474954101980155571056944200985 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42460512514044161853116439257784045090213861994794366032212833913753219 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G002082E0AtanDown ^ 2)) * q11EdgeS003G002082E0AtanH3)) = N3.frac (42460512514044161853116439257784045090213861994794366032212833913753219) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42460512514044161853116439257784045090213861994794366032212833913753219 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42460512514044161853116439257784045090213861994794366032212833913753219 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G002082E0AtanDown ^ 2)) * q11EdgeS003G002082E0AtanH3)) = q11EdgeS003G002082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082E0AtanDown ^ 2) 2 3 q11EdgeS003G002082E0AtanH3 q11EdgeS003G002082E0AtanH2 q11EdgeS003G002082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6db468c67f535b80 : q11EdgeS003G002082E0AtanH1 = N3.frac (5351946726164683053366107762331175486690504134895050011193970215545971942495247374444497546221) (((495 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G002082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082E0AtanH1_exact : hsum (-q11EdgeS003G002082E0AtanDown ^ 2) 1 5 = q11EdgeS003G002082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G002082E0AtanDown = N3.frac (24663510151) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24663510151 : Int) * (24663510151 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (608288732968480042801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanDown) = N3.frac (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082E0AtanDown ^ 2) = (q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanDown) := pow_two q11EdgeS003G002082E0AtanDown
  have hBridge8 : (q11EdgeS003G002082E0AtanDown ^ 2) = N3.frac (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082E0AtanDown ^ 2)) = N3.frac (-608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082E0AtanH1 = N3.frac (5351946726164683053366107762331175486690504134895050011193970215545971942495247374444497546221) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6db468c67f535b80
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082E0AtanH2 = N3.frac (42460512514044161853116439257784045090213861994794366032212833913753219) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6a628f63828459cc
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-608288732968480042801 : Int) * (42460512514044161853116439257784045090213861994794366032212833913753219 : Int) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (-25828251358360214382588855069582858485372424383021690485440570749594688879961529879671526419 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082E0AtanDown ^ 2)) * q11EdgeS003G002082E0AtanH2) = N3.frac (-25828251358360214382588855069582858485372424383021690485440570749594688879961529879671526419) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 304 : Nat) : Int) + (-25828251358360214382588855069582858485372424383021690485440570749594688879961529879671526419 : Int) * 3) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (5351946726164683053366107762331175486690504134895050011193970215545971942495247374444497546221 : Int) * 3 * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G002082E0AtanDown ^ 2)) * q11EdgeS003G002082E0AtanH2)) = N3.frac (5351946726164683053366107762331175486690504134895050011193970215545971942495247374444497546221) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (5351946726164683053366107762331175486690504134895050011193970215545971942495247374444497546221 : Int) * ((495 * 2 ^ 304 : Nat) : Int) = (5351946726164683053366107762331175486690504134895050011193970215545971942495247374444497546221 : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G002082E0AtanDown ^ 2)) * q11EdgeS003G002082E0AtanH2)) = q11EdgeS003G002082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082E0AtanDown ^ 2) 1 4 q11EdgeS003G002082E0AtanH2 q11EdgeS003G002082E0AtanH1 q11EdgeS003G002082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0a3b4ee6444f0282 : q11EdgeS003G002082E0AtanH0 = N3.frac (1215744037807980680757744201005570656581000708872482027914861135732907619541621860246750747355793104298519999894312099) (((495 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G002082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082E0AtanH0_exact : hsum (-q11EdgeS003G002082E0AtanDown ^ 2) 0 6 = q11EdgeS003G002082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G002082E0AtanDown = N3.frac (24663510151) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24663510151 : Int) * (24663510151 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (608288732968480042801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanDown) = N3.frac (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082E0AtanDown ^ 2) = (q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanDown) := pow_two q11EdgeS003G002082E0AtanDown
  have hBridge8 : (q11EdgeS003G002082E0AtanDown ^ 2) = N3.frac (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082E0AtanDown ^ 2)) = N3.frac (-608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082E0AtanH0 = N3.frac (1215744037807980680757744201005570656581000708872482027914861135732907619541621860246750747355793104298519999894312099) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0a3b4ee6444f0282
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082E0AtanH1 = N3.frac (5351946726164683053366107762331175486690504134895050011193970215545971942495247374444497546221) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6db468c67f535b80
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-608288732968480042801 : Int) * (5351946726164683053366107762331175486690504134895050011193970215545971942495247374444497546221 : Int) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (-3255528892973519872138602092622395513653724807542728374789191460944397764073093043878114904708973338935053555805021 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082E0AtanDown ^ 2)) * q11EdgeS003G002082E0AtanH1) = N3.frac (-3255528892973519872138602092622395513653724807542728374789191460944397764073093043878114904708973338935053555805021) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 380 : Nat) : Int) + (-3255528892973519872138602092622395513653724807542728374789191460944397764073093043878114904708973338935053555805021 : Int) * 1) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (1215744037807980680757744201005570656581000708872482027914861135732907619541621860246750747355793104298519999894312099 : Int) * 1 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G002082E0AtanDown ^ 2)) * q11EdgeS003G002082E0AtanH1)) = N3.frac (1215744037807980680757744201005570656581000708872482027914861135732907619541621860246750747355793104298519999894312099) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1215744037807980680757744201005570656581000708872482027914861135732907619541621860246750747355793104298519999894312099 : Int) * ((495 * 2 ^ 380 : Nat) : Int) = (1215744037807980680757744201005570656581000708872482027914861135732907619541621860246750747355793104298519999894312099 : Int) * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G002082E0AtanDown ^ 2)) * q11EdgeS003G002082E0AtanH1)) = q11EdgeS003G002082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082E0AtanDown ^ 2) 0 5 q11EdgeS003G002082E0AtanH1 q11EdgeS003G002082E0AtanH0 q11EdgeS003G002082E0AtanH1_exact hBridge33
theorem q11EdgeS003G002082E0AtanP0_exact : (q11EdgeS003G002082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G002082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G002082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G002082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9d0a60e49e58b825 : q11EdgeS003G002082E0AtanP1 = N3.frac (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G002082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082E0AtanP1_exact : (q11EdgeS003G002082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G002082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G002082E0AtanP1 = N3.frac (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9d0a60e49e58b825
  have hBridge2 : q11EdgeS003G002082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G002082E0AtanDown = N3.frac (24663510151) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24663510151 : Int) * (24663510151 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (608288732968480042801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanDown) = N3.frac (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082E0AtanDown ^ 2) = (q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanDown) := pow_two q11EdgeS003G002082E0AtanDown
  have hBridge10 : (q11EdgeS003G002082E0AtanDown ^ 2) = N3.frac (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (608288732968480042801 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (608288732968480042801 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082E0AtanP0 * (q11EdgeS003G002082E0AtanDown ^ 2)) = N3.frac (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (608288732968480042801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (608288732968480042801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082E0AtanP0 * (q11EdgeS003G002082E0AtanDown ^ 2)) = q11EdgeS003G002082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082E0AtanDown ^ 2) 0 q11EdgeS003G002082E0AtanP0 q11EdgeS003G002082E0AtanP1 q11EdgeS003G002082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_440780063c0343c8 : q11EdgeS003G002082E0AtanP2 = N3.frac (370015182656398819343405629967826791925601) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G002082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082E0AtanP2_exact : (q11EdgeS003G002082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G002082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G002082E0AtanP2 = N3.frac (370015182656398819343405629967826791925601) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_440780063c0343c8
  have hBridge2 : q11EdgeS003G002082E0AtanP1 = N3.frac (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9d0a60e49e58b825
  have hBridge3 : q11EdgeS003G002082E0AtanDown = N3.frac (24663510151) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24663510151 : Int) * (24663510151 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (608288732968480042801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanDown) = N3.frac (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082E0AtanDown ^ 2) = (q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanDown) := pow_two q11EdgeS003G002082E0AtanDown
  have hBridge10 : (q11EdgeS003G002082E0AtanDown ^ 2) = N3.frac (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (608288732968480042801 : Int) * (608288732968480042801 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (370015182656398819343405629967826791925601 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082E0AtanP1 * (q11EdgeS003G002082E0AtanDown ^ 2)) = N3.frac (370015182656398819343405629967826791925601) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (370015182656398819343405629967826791925601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (370015182656398819343405629967826791925601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082E0AtanP1 * (q11EdgeS003G002082E0AtanDown ^ 2)) = q11EdgeS003G002082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082E0AtanDown ^ 2) 1 q11EdgeS003G002082E0AtanP1 q11EdgeS003G002082E0AtanP2 q11EdgeS003G002082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_46c019eec36014a3 : q11EdgeS003G002082E0AtanP3 = N3.frac (225076066637161549440786244649017911284396930324992577687648401) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G002082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082E0AtanP3_exact : (q11EdgeS003G002082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G002082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G002082E0AtanP3 = N3.frac (225076066637161549440786244649017911284396930324992577687648401) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_46c019eec36014a3
  have hBridge2 : q11EdgeS003G002082E0AtanP2 = N3.frac (370015182656398819343405629967826791925601) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_440780063c0343c8
  have hBridge3 : q11EdgeS003G002082E0AtanDown = N3.frac (24663510151) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24663510151 : Int) * (24663510151 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (608288732968480042801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanDown) = N3.frac (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082E0AtanDown ^ 2) = (q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanDown) := pow_two q11EdgeS003G002082E0AtanDown
  have hBridge10 : (q11EdgeS003G002082E0AtanDown ^ 2) = N3.frac (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (370015182656398819343405629967826791925601 : Int) * (608288732968480042801 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (225076066637161549440786244649017911284396930324992577687648401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082E0AtanP2 * (q11EdgeS003G002082E0AtanDown ^ 2)) = N3.frac (225076066637161549440786244649017911284396930324992577687648401) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (225076066637161549440786244649017911284396930324992577687648401 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (225076066637161549440786244649017911284396930324992577687648401 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082E0AtanP2 * (q11EdgeS003G002082E0AtanDown ^ 2)) = q11EdgeS003G002082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082E0AtanDown ^ 2) 2 q11EdgeS003G002082E0AtanP2 q11EdgeS003G002082E0AtanP3 q11EdgeS003G002082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f94e3d4c416aabbb : q11EdgeS003G002082E0AtanP4 = N3.frac (136911235396248181638730119380157030133247224075410442955652964385058573009519211201) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G002082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082E0AtanP4_exact : (q11EdgeS003G002082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G002082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G002082E0AtanP4 = N3.frac (136911235396248181638730119380157030133247224075410442955652964385058573009519211201) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f94e3d4c416aabbb
  have hBridge2 : q11EdgeS003G002082E0AtanP3 = N3.frac (225076066637161549440786244649017911284396930324992577687648401) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_46c019eec36014a3
  have hBridge3 : q11EdgeS003G002082E0AtanDown = N3.frac (24663510151) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24663510151 : Int) * (24663510151 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (608288732968480042801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanDown) = N3.frac (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082E0AtanDown ^ 2) = (q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanDown) := pow_two q11EdgeS003G002082E0AtanDown
  have hBridge10 : (q11EdgeS003G002082E0AtanDown ^ 2) = N3.frac (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (225076066637161549440786244649017911284396930324992577687648401 : Int) * (608288732968480042801 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (136911235396248181638730119380157030133247224075410442955652964385058573009519211201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082E0AtanP3 * (q11EdgeS003G002082E0AtanDown ^ 2)) = N3.frac (136911235396248181638730119380157030133247224075410442955652964385058573009519211201) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (136911235396248181638730119380157030133247224075410442955652964385058573009519211201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (136911235396248181638730119380157030133247224075410442955652964385058573009519211201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082E0AtanP3 * (q11EdgeS003G002082E0AtanDown ^ 2)) = q11EdgeS003G002082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082E0AtanDown ^ 2) 3 q11EdgeS003G002082E0AtanP3 q11EdgeS003G002082E0AtanP4 q11EdgeS003G002082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_621213b4b3d30ee5 : q11EdgeS003G002082E0AtanP5 = N3.frac (83281561908333123082825051556260114157221065108899609030720417383161591014233920344247636176376238614001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G002082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082E0AtanP5_exact : (q11EdgeS003G002082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G002082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G002082E0AtanP5 = N3.frac (83281561908333123082825051556260114157221065108899609030720417383161591014233920344247636176376238614001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_621213b4b3d30ee5
  have hBridge2 : q11EdgeS003G002082E0AtanP4 = N3.frac (136911235396248181638730119380157030133247224075410442955652964385058573009519211201) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f94e3d4c416aabbb
  have hBridge3 : q11EdgeS003G002082E0AtanDown = N3.frac (24663510151) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24663510151 : Int) * (24663510151 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (608288732968480042801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanDown) = N3.frac (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082E0AtanDown ^ 2) = (q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanDown) := pow_two q11EdgeS003G002082E0AtanDown
  have hBridge10 : (q11EdgeS003G002082E0AtanDown ^ 2) = N3.frac (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (136911235396248181638730119380157030133247224075410442955652964385058573009519211201 : Int) * (608288732968480042801 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (83281561908333123082825051556260114157221065108899609030720417383161591014233920344247636176376238614001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082E0AtanP4 * (q11EdgeS003G002082E0AtanDown ^ 2)) = N3.frac (83281561908333123082825051556260114157221065108899609030720417383161591014233920344247636176376238614001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83281561908333123082825051556260114157221065108899609030720417383161591014233920344247636176376238614001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (83281561908333123082825051556260114157221065108899609030720417383161591014233920344247636176376238614001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082E0AtanP4 * (q11EdgeS003G002082E0AtanDown ^ 2)) = q11EdgeS003G002082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082E0AtanDown ^ 2) 4 q11EdgeS003G002082E0AtanP4 q11EdgeS003G002082E0AtanP5 q11EdgeS003G002082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ab1a5c71323cc777 : q11EdgeS003G002082E0AtanP6 = N3.frac (50659235772855986315168175870812498502073077357256588272478572816598398300259867439755922278948205879680041294699077397856801) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G002082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082E0AtanP6_exact : (q11EdgeS003G002082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G002082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G002082E0AtanP6 = N3.frac (50659235772855986315168175870812498502073077357256588272478572816598398300259867439755922278948205879680041294699077397856801) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ab1a5c71323cc777
  have hBridge2 : q11EdgeS003G002082E0AtanP5 = N3.frac (83281561908333123082825051556260114157221065108899609030720417383161591014233920344247636176376238614001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_621213b4b3d30ee5
  have hBridge3 : q11EdgeS003G002082E0AtanDown = N3.frac (24663510151) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24663510151 : Int) * (24663510151 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (608288732968480042801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanDown) = N3.frac (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082E0AtanDown ^ 2) = (q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanDown) := pow_two q11EdgeS003G002082E0AtanDown
  have hBridge10 : (q11EdgeS003G002082E0AtanDown ^ 2) = N3.frac (608288732968480042801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (83281561908333123082825051556260114157221065108899609030720417383161591014233920344247636176376238614001 : Int) * (608288732968480042801 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (50659235772855986315168175870812498502073077357256588272478572816598398300259867439755922278948205879680041294699077397856801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082E0AtanP5 * (q11EdgeS003G002082E0AtanDown ^ 2)) = N3.frac (50659235772855986315168175870812498502073077357256588272478572816598398300259867439755922278948205879680041294699077397856801) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50659235772855986315168175870812498502073077357256588272478572816598398300259867439755922278948205879680041294699077397856801 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (50659235772855986315168175870812498502073077357256588272478572816598398300259867439755922278948205879680041294699077397856801 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082E0AtanP5 * (q11EdgeS003G002082E0AtanDown ^ 2)) = q11EdgeS003G002082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082E0AtanDown ^ 2) 5 q11EdgeS003G002082E0AtanP5 q11EdgeS003G002082E0AtanP6 q11EdgeS003G002082E0AtanP5_exact hBridge19
def q11EdgeS003G002082E0AtanSeries : QI := ⟨((29452357087433878397367886130113540874942233074529164826504721046216010510239308770720510909898496183701484915153645463154806831995693326032175322928087 : Rat) / (6435 * 2 ^ 494)), ((29452357087734456597811757350506632206699782179905577800611751177219525637676109500722323823023827657251829616062213459370404365494953668485240790936617 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS003G002082E0AtanShifted : QI := ⟨((29452357087433878397367886130113540874942233074529164826504721046216010510239308770720510909898496183701484915153645463154806831995693326032175322928087 : Rat) / (6435 * 2 ^ 494)), ((29452357087734456597811757350506632206699782179905577800611751177219525637676109500722323823023827657251829616062213459370404365494953668485240790936617 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS003G002082E0AtanPositive : QI := ⟨((9299136647552248952384932508878495579987458915485721261339688247413798062127322787462066684632820688163295328275759701826927959870252511781864926025124321044975059259 : Rat) / (122737884521484375 * 2 ^ 494)), ((9299136647557982026613019308534116694330910630370812575973004164135517737715209403003229512642945138522219978253066520197189158511837893767087550321643416502019555013 : Rat) / (122737884521484375 * 2 ^ 494))⟩
def q11EdgeS003G002082E0AtanValue : QI := ⟨((814359128305 : Rat) / 549755813888), ((407179564153 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_8b17c905290fb3f8 : q11EdgeS003G002082E0AtanSeries.lo = N3.frac (29452357087433878397367886130113540874942233074529164826504721046216010510239308770720510909898496183701484915153645463154806831995693326032175322928087) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G002082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a19382f7a89b276e : q11EdgeS003G002082E0AtanSeries.hi = N3.frac (29452357087734456597811757350506632206699782179905577800611751177219525637676109500722323823023827657251829616062213459370404365494953668485240790936617) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G002082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082E0AtanSeries_exact : atser q11EdgeS003G002082E0AtanRatio = q11EdgeS003G002082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G002082E0AtanRatio q11EdgeS003G002082E0AtanDown q11EdgeS003G002082E0AtanUp q11EdgeS003G002082E0AtanH0 q11EdgeS003G002082E0AtanP6 q11EdgeS003G002082E0AtanSeries
    q11EdgeS003G002082E0AtanDown_exact q11EdgeS003G002082E0AtanUp_exact q11EdgeS003G002082E0AtanH0_exact q11EdgeS003G002082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082E0AtanDown = N3.frac (24663510151) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G002082E0AtanUp = N3.frac (98654040605) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G002082E0AtanH0 = N3.frac (1215744037807980680757744201005570656581000708872482027914861135732907619541621860246750747355793104298519999894312099) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0a3b4ee6444f0282
  have hBridge7 : q11EdgeS003G002082E0AtanP6 = N3.frac (50659235772855986315168175870812498502073077357256588272478572816598398300259867439755922278948205879680041294699077397856801) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ab1a5c71323cc777
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (24663510151 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24663510151 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G002082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (24663510151 : Int) * (1215744037807980680757744201005570656581000708872482027914861135732907619541621860246750747355793104298519999894312099 : Int) * (((495 * 2 ^ 418 : Nat) : Int) : Int) = (29984515417494859308680514473362276296133245937014656260043242984903955899310036717199240422176439636522349751669885380848616949 : Int) * 274877906944 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanH0) = N3.frac (29984515417494859308680514473362276296133245937014656260043242984903955899310036717199240422176439636522349751669885380848616949) (((495 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24663510151 : Int) * (50659235772855986315168175870812498502073077357256588272478572816598398300259867439755922278948205879680041294699077397856801 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1249434575725735948745267390861937321423551637944506118369902834592167257768800386538334570089206129316726583103909877892375877107886951 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanP6) = N3.frac (1249434575725735948745267390861937321423551637944506118369902834592167257768800386538334570089206129316726583103909877892375877107886951) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1249434575725735948745267390861937321423551637944506118369902834592167257768800386538334570089206129316726583103909877892375877107886951 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1249434575725735948745267390861937321423551637944506118369902834592167257768800386538334570089206129316726583103909877892375877107886951 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanP6) / (13 : Rat)) = N3.frac (1249434575725735948745267390861937321423551637944506118369902834592167257768800386538334570089206129316726583103909877892375877107886951) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((29984515417494859308680514473362276296133245937014656260043242984903955899310036717199240422176439636522349751669885380848616949 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1249434575725735948745267390861937321423551637944506118369902834592167257768800386538334570089206129316726583103909877892375877107886951 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (29452357087433878397367886130113540874942233074529164826504721046216010510239308770720510909898496183701484915153645463154806831995693326032175322928087 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanH0) - ((q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanP6) / (13 : Rat))) = N3.frac (29452357087433878397367886130113540874942233074529164826504721046216010510239308770720510909898496183701484915153645463154806831995693326032175322928087) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((29984515417494859308680514473362276296133245937014656260043242984903955899310036717199240422176439636522349751669885380848616949 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1249434575725735948745267390861937321423551637944506118369902834592167257768800386538334570089206129316726583103909877892375877107886951 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (29452357087435115337597854608702798689659186392477374142626286107273196714045555016305702022281169134925873229221669022472079702774806778150512131009577 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanH0) + ((q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanP6) / (13 : Rat))) = N3.frac (29452357087435115337597854608702798689659186392477374142626286107273196714045555016305702022281169134925873229221669022472079702774806778150512131009577) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((98654040605 : Int) * 274877906944 - (24663510151 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G002082E0AtanUp - q11EdgeS003G002082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((29452357087435115337597854608702798689659186392477374142626286107273196714045555016305702022281169134925873229221669022472079702774806778150512131009577 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 494 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (29452357087734456597811757350506632206699782179905577800611751177219525637676109500722323823023827657251829616062213459370404365494953668485240790936617 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanH0) + ((q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G002082E0AtanUp - q11EdgeS003G002082E0AtanDown)) = N3.frac (29452357087734456597811757350506632206699782179905577800611751177219525637676109500722323823023827657251829616062213459370404365494953668485240790936617) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G002082E0AtanSeries.lo = N3.frac (29452357087433878397367886130113540874942233074529164826504721046216010510239308770720510909898496183701484915153645463154806831995693326032175322928087) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8b17c905290fb3f8
  have hBridge52 : q11EdgeS003G002082E0AtanSeries.hi = N3.frac (29452357087734456597811757350506632206699782179905577800611751177219525637676109500722323823023827657251829616062213459370404365494953668485240790936617) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a19382f7a89b276e
  have hInt53 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (29452357087433878397367886130113540874942233074529164826504721046216010510239308770720510909898496183701484915153645463154806831995693326032175322928087 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (29452357087433878397367886130113540874942233074529164826504721046216010510239308770720510909898496183701484915153645463154806831995693326032175322928087 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanH0) - ((q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanP6) / (13 : Rat))) = q11EdgeS003G002082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (29452357087734456597811757350506632206699782179905577800611751177219525637676109500722323823023827657251829616062213459370404365494953668485240790936617 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (29452357087734456597811757350506632206699782179905577800611751177219525637676109500722323823023827657251829616062213459370404365494953668485240790936617 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanH0) + ((q11EdgeS003G002082E0AtanDown * q11EdgeS003G002082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G002082E0AtanUp - q11EdgeS003G002082E0AtanDown)) = q11EdgeS003G002082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c7b0ad349641e6c5 : q11EdgeS003G002082E0AtanShifted.lo = N3.frac (29452357087433878397367886130113540874942233074529164826504721046216010510239308770720510909898496183701484915153645463154806831995693326032175322928087) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G002082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e544f42c73a9afe2 : q11EdgeS003G002082E0AtanShifted.hi = N3.frac (29452357087734456597811757350506632206699782179905577800611751177219525637676109500722323823023827657251829616062213459370404365494953668485240790936617) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G002082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082E0AtanShifted_exact : atanS q11EdgeS003G002082E0AtanReduced = q11EdgeS003G002082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G002082E0AtanReduced q11EdgeS003G002082E0AtanRatio q11EdgeS003G002082E0AtanIndex q11EdgeS003G002082E0AtanSeries q11EdgeS003G002082E0AtanShifted
    q11EdgeS003G002082E0AtanIndex_exact q11EdgeS003G002082E0AtanRatio_exact q11EdgeS003G002082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082E0AtanSeries.lo = N3.frac (29452357087433878397367886130113540874942233074529164826504721046216010510239308770720510909898496183701484915153645463154806831995693326032175322928087) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8b17c905290fb3f8
  have hBridge5 : q11EdgeS003G002082E0AtanSeries.hi = N3.frac (29452357087734456597811757350506632206699782179905577800611751177219525637676109500722323823023827657251829616062213459370404365494953668485240790936617) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a19382f7a89b276e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (29452357087433878397367886130113540874942233074529164826504721046216010510239308770720510909898496183701484915153645463154806831995693326032175322928087 : Int) * 1) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (29452357087433878397367886130113540874942233074529164826504721046216010510239308770720510909898496183701484915153645463154806831995693326032175322928087 : Int) * 1 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G002082E0AtanSeries.lo) = N3.frac (29452357087433878397367886130113540874942233074529164826504721046216010510239308770720510909898496183701484915153645463154806831995693326032175322928087) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (29452357087734456597811757350506632206699782179905577800611751177219525637676109500722323823023827657251829616062213459370404365494953668485240790936617 : Int) * 1) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (29452357087734456597811757350506632206699782179905577800611751177219525637676109500722323823023827657251829616062213459370404365494953668485240790936617 : Int) * 1 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G002082E0AtanSeries.hi) = N3.frac (29452357087734456597811757350506632206699782179905577800611751177219525637676109500722323823023827657251829616062213459370404365494953668485240790936617) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G002082E0AtanShifted.lo = N3.frac (29452357087433878397367886130113540874942233074529164826504721046216010510239308770720510909898496183701484915153645463154806831995693326032175322928087) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c7b0ad349641e6c5
  have hBridge17 : q11EdgeS003G002082E0AtanShifted.hi = N3.frac (29452357087734456597811757350506632206699782179905577800611751177219525637676109500722323823023827657251829616062213459370404365494953668485240790936617) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e544f42c73a9afe2
  have hInt18 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (29452357087433878397367886130113540874942233074529164826504721046216010510239308770720510909898496183701484915153645463154806831995693326032175322928087 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (29452357087433878397367886130113540874942233074529164826504721046216010510239308770720510909898496183701484915153645463154806831995693326032175322928087 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G002082E0AtanSeries.lo) = q11EdgeS003G002082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (29452357087734456597811757350506632206699782179905577800611751177219525637676109500722323823023827657251829616062213459370404365494953668485240790936617 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (29452357087734456597811757350506632206699782179905577800611751177219525637676109500722323823023827657251829616062213459370404365494953668485240790936617 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G002082E0AtanSeries.hi) = q11EdgeS003G002082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G002082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f1d5d11e6e839b67 : q11EdgeS003G002082E0AtanPositive.lo = N3.frac (9299136647552248952384932508878495579987458915485721261339688247413798062127322787462066684632820688163295328275759701826927959870252511781864926025124321044975059259) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G002082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4a83db7c671cd55c : q11EdgeS003G002082E0AtanPositive.hi = N3.frac (9299136647557982026613019308534116694330910630370812575973004164135517737715209403003229512642945138522219978253066520197189158511837893767087550321643416502019555013) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G002082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082E0AtanPositive_exact : atanP q11EdgeS003G002082E0AtanMagnitude = q11EdgeS003G002082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G002082E0AtanMagnitude q11EdgeS003G002082E0AtanReduced q11EdgeS003G002082E0AtanShifted q11EdgeS003G002082E0AtanPositive
    q11EdgeS003G002082E0AtanReduced_exact q11EdgeS003G002082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082E0AtanMagnitude = N3.frac (12025331116166429748409) (1078976769550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt7 : (1 : Int) * 1078976769550000000000 < (12025331116166429748409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10946354346616429748408 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G002082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G002082E0AtanShifted.lo = N3.frac (29452357087433878397367886130113540874942233074529164826504721046216010510239308770720510909898496183701484915153645463154806831995693326032175322928087) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c7b0ad349641e6c5
  have hBridge24 : q11EdgeS003G002082E0AtanShifted.hi = N3.frac (29452357087734456597811757350506632206699782179905577800611751177219525637676109500722323823023827657251829616062213459370404365494953668485240790936617) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e544f42c73a9afe2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) - (29452357087734456597811757350506632206699782179905577800611751177219525637676109500722323823023827657251829616062213459370404365494953668485240790936617 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (9299136647552248952384932508878495579987458915485721261339688247413798062127322787462066684632820688163295328275759701826927959870252511781864926025124321044975059259 : Int) * 100000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G002082E0AtanShifted.hi) = N3.frac (9299136647552248952384932508878495579987458915485721261339688247413798062127322787462066684632820688163295328275759701826927959870252511781864926025124321044975059259) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) - (29452357087433878397367886130113540874942233074529164826504721046216010510239308770720510909898496183701484915153645463154806831995693326032175322928087 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (9299136647557982026613019308534116694330910630370812575973004164135517737715209403003229512642945138522219978253066520197189158511837893767087550321643416502019555013 : Int) * 200000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G002082E0AtanShifted.lo) = N3.frac (9299136647557982026613019308534116694330910630370812575973004164135517737715209403003229512642945138522219978253066520197189158511837893767087550321643416502019555013) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G002082E0AtanPositive.lo = N3.frac (9299136647552248952384932508878495579987458915485721261339688247413798062127322787462066684632820688163295328275759701826927959870252511781864926025124321044975059259) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f1d5d11e6e839b67
  have hBridge46 : q11EdgeS003G002082E0AtanPositive.hi = N3.frac (9299136647557982026613019308534116694330910630370812575973004164135517737715209403003229512642945138522219978253066520197189158511837893767087550321643416502019555013) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4a83db7c671cd55c
  have hInt47 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (9299136647552248952384932508878495579987458915485721261339688247413798062127322787462066684632820688163295328275759701826927959870252511781864926025124321044975059259 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (9299136647552248952384932508878495579987458915485721261339688247413798062127322787462066684632820688163295328275759701826927959870252511781864926025124321044975059259 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G002082E0AtanShifted.hi) = q11EdgeS003G002082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (9299136647557982026613019308534116694330910630370812575973004164135517737715209403003229512642945138522219978253066520197189158511837893767087550321643416502019555013 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (9299136647557982026613019308534116694330910630370812575973004164135517737715209403003229512642945138522219978253066520197189158511837893767087550321643416502019555013 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G002082E0AtanShifted.lo) = q11EdgeS003G002082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G002082E0AtanValue_exact : atanI q11EdgeS003G002082E0AtanArgument = q11EdgeS003G002082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G002082E0AtanArgument q11EdgeS003G002082E0AtanMagnitude q11EdgeS003G002082E0AtanPositive q11EdgeS003G002082E0AtanValue
    q11EdgeS003G002082E0AtanMagnitude_exact q11EdgeS003G002082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082E0AtanArgument = N3.frac (12025331116166429748409) (1078976769550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt7 : (0 : Int) * 1078976769550000000000 ≤ (12025331116166429748409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12025331116166429748409 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G002082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G002082E0AtanPositive.lo = N3.frac (9299136647552248952384932508878495579987458915485721261339688247413798062127322787462066684632820688163295328275759701826927959870252511781864926025124321044975059259) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f1d5d11e6e839b67
  have hBridge10 : q11EdgeS003G002082E0AtanPositive.hi = N3.frac (9299136647557982026613019308534116694330910630370812575973004164135517737715209403003229512642945138522219978253066520197189158511837893767087550321643416502019555013) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4a83db7c671cd55c
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1628718256610 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) ≤ (9299136647552248952384932508878495579987458915485721261339688247413798062127322787462066684632820688163295328275759701826927959870252511781864926025124321044975059259 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3341194309621923865060370143457440906218767352902638283448736871943949474639067081327892648416966687182548051054812428571719624323366615287343416927340711185150377984 rfl
  have hInt13 : (9299136647552248952384932508878495579987458915485721261339688247413798062127322787462066684632820688163295328275759701826927959870252511781864926025124321044975059259 : Int) * 1099511627776 < ((1628718256610 : Int)+1) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2936446915779141762733560535829754461747554224612702140232099076552696506393805345382785405712274198571666418247141202157095289269202170945774483872659288814849622015 rfl
  have hBridge14 : (rdn q11EdgeS003G002082E0AtanPositive.lo) = N3.frac (1628718256610) 1099511627776 := root129_rdn_cert (1628718256610 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1628718256612 : Int)-1) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) < (9299136647557982026613019308534116694330910630370812575973004164135517737715209403003229512642945138522219978253066520197189158511837893767087550321643416502019555013 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3367134860905210024836807124253862098017845922264250014915559043051165894993634811892676016766275146907994908622328786545328062589671847062423052769460923726810841087 rfl
  have hInt17 : (9299136647557982026613019308534116694330910630370812575973004164135517737715209403003229512642945138522219978253066520197189158511837893767087550321643416502019555013 : Int) * 1099511627776 ≤ (1628718256612 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2910506364495855602957123555033333269948475655251090408765276905445480086039237614818002037362965738846219560679624844183486851002896939170694848030539076273189158912 rfl
  have hBridge18 : (rup q11EdgeS003G002082E0AtanPositive.hi) = N3.frac (1628718256612) 1099511627776 := root129_rup_cert (1628718256612 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G002082E0AtanValue.lo = N3.frac (814359128305) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G002082E0AtanValue.hi = N3.frac (407179564153) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1628718256610 : Int) * 549755813888 = (814359128305 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G002082E0AtanPositive.lo) = q11EdgeS003G002082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1628718256612 : Int) * 274877906944 = (407179564153 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G002082E0AtanPositive.hi) = q11EdgeS003G002082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G002082E0 : EV := ⟨⟨((926715957 : Rat) / 68719476736), ((14827455691 : Rat) / 1099511627776)⟩, ⟨((479797093799 : Rat) / 549755813888), ((1919188375513 : Rat) / 2199023255552)⟩, ⟨((814359128305 : Rat) / 549755813888), ((407179564153 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G002082E0AtU_exact : edge q11EdgeS003G002082E0U q11EdgeS003G002082Y = q11EdgeS003G002082E0 := by
  refine q11Edge082_exact q11EdgeS003G002082E0U q11EdgeS003G002082Y q11EdgeS003G002082E0LogArgument q11EdgeS003G002082E0AtanArgument q11EdgeS003G002082E0LogValue q11EdgeS003G002082E0AtanValue q11EdgeS003G002082E0
    q11EdgeS003G002082E0LogArgument_exact q11EdgeS003G002082E0AtanArgument_exact q11EdgeS003G002082E0LogValue_exact q11EdgeS003G002082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082E0U = N3.frac (12025331116166429748409) (5044400025523104205000) := rfl
  have hBridge5 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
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
  have hInt17 : 0 < (5044400025523104205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5044400025523104204999 rfl
  have hInt18 : (0 : Int) * 5044400025523104205000 ≤ (12025331116166429748409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12025331116166429748409 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G002082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008880005104620841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008880005104620840 rfl
  have hInt22 : (0 : Int) * 1008880005104620841 ≤ (215795353910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215795353910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G002082E0LogValue.lo = N3.frac (479797093799) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G002082E0LogValue.hi = N3.frac (1919188375513) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (479797093799 : Int) * (549755813888 : Int) = (479797093799 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082E0LogValue.lo) = N3.frac (479797093799) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1919188375513 : Int) * (2199023255552 : Int) = (1919188375513 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082E0LogValue.hi) = N3.frac (1919188375513) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G002082E0AtanValue.lo = N3.frac (814359128305) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G002082E0AtanValue.hi = N3.frac (407179564153) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((479797093799 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-69958720089 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082E0LogValue.lo) - (1 : Rat)) = N3.frac (-69958720089) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2773188241608102125168010199040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12025331116166429748409 : Int) * (-69958720089 : Int) * (2773188241608102125168010199040000 : Int) = (-841276773533429201507427924088401 : Int) * 5044400025523104205000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082E0LogValue.lo) - (1 : Rat))) = N3.frac (-841276773533429201507427924088401) (2773188241608102125168010199040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4333106627512659570575015936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (215795353910000000 : Int) * (814359128305 : Int) * (4333106627512659570575015936 : Int) = (1372929033612629479863671875 : Int) * 1008880005104620841 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G002082Y * q11EdgeS003G002082E0AtanValue.lo) = N3.frac (1372929033612629479863671875) (4333106627512659570575015936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2773188241608102125168010199040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4333106627512659570575015936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2773188241608102125168010199040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-841276773533429201507427924088401 : Int) * 4333106627512659570575015936 + (1372929033612629479863671875 : Int) * 2773188241608102125168010199040000) * (2773188241608102125168010199040000 : Int) = (37397807978653665605322075911599 : Int) * 2773188241608102125168010199040000 * 4333106627512659570575015936 := rfl
  have hBridge57 : ((q11EdgeS003G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082E0AtanValue.lo)) = N3.frac (37397807978653665605322075911599) (2773188241608102125168010199040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1919188375513 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-279834880039 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082E0LogValue.hi) - (1 : Rat)) = N3.frac (-279834880039) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12025331116166429748409 : Int) * (-279834880039 : Int) * (11092752966432408500672040796160000 : Int) = (-3365107090321686842204953466107951 : Int) * 5044400025523104205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082E0LogValue.hi) - (1 : Rat))) = N3.frac (-3365107090321686842204953466107951) (11092752966432408500672040796160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2166553313756329785287507968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (215795353910000000 : Int) * (407179564153 : Int) * (2166553313756329785287507968 : Int) = (686464516807157690533046875 : Int) * 1008880005104620841 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G002082Y * q11EdgeS003G002082E0AtanValue.hi) = N3.frac (686464516807157690533046875) (2166553313756329785287507968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2166553313756329785287507968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3365107090321686842204953466107951 : Int) * 2166553313756329785287507968 + (686464516807157690533046875 : Int) * 11092752966432408500672040796160000) * (11092752966432408500672040796160000 : Int) = (149591235730960533324246533892049 : Int) * 11092752966432408500672040796160000 * 2166553313756329785287507968 := rfl
  have hBridge77 : ((q11EdgeS003G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082E0AtanValue.hi)) = N3.frac (149591235730960533324246533892049) (11092752966432408500672040796160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2773188241608102125168010199040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (14827455312 : Int) * 2773188241608102125168010199040000 ≤ (37397807978653665605322075911599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1655778852595958336083830268493824 rfl
  have hInt80 : (37397807978653665605322075911599 : Int) * 1099511627776 < ((14827455312 : Int)+1) * 2773188241608102125168010199040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1117409389012143789084179930546175 rfl
  have hBridge81 : (rdn ((q11EdgeS003G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082E0AtanValue.lo))) = N3.frac (14827455312) 1099511627776 := root129_rdn_cert (14827455312 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11092752966432408500672040796160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((14827455691 : Int)-1) * 11092752966432408500672040796160000 < (149591235730960533324246533892049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9679154771661378761438026503553023 rfl
  have hInt84 : (149591235730960533324246533892049 : Int) * 1099511627776 ≤ (14827455691 : Int) * 11092752966432408500672040796160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1413598194771029739234014292606976 rfl
  have hBridge85 : (rup ((q11EdgeS003G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082E0AtanValue.hi))) = N3.frac (14827455691) 1099511627776 := root129_rup_cert (14827455691 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G002082E0.g.lo = N3.frac (926715957) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (14827455312 : Int) * 68719476736 = (926715957 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082E0AtanValue.lo))) = q11EdgeS003G002082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G002082E0.g.hi = N3.frac (14827455691) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (14827455691 : Int) * 1099511627776 = (14827455691 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082E0AtanValue.hi))) = q11EdgeS003G002082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G002082E0.l.lo = N3.frac (479797093799) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (479797093799 : Int) * 549755813888 = (479797093799 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082E0LogValue.lo) = q11EdgeS003G002082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G002082E0.l.hi = N3.frac (1919188375513) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1919188375513 : Int) * 2199023255552 = (1919188375513 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082E0LogValue.hi) = q11EdgeS003G002082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G002082E0.a.lo = N3.frac (814359128305) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (814359128305 : Int) * 549755813888 = (814359128305 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G002082E0AtanValue.lo = q11EdgeS003G002082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G002082E0.a.hi = N3.frac (407179564153) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (407179564153 : Int) * 274877906944 = (407179564153 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G002082E0AtanValue.hi = q11EdgeS003G002082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G002082E0_exact : edge (q11EdgeS003G002082X) q11EdgeS003G002082Y = q11EdgeS003G002082E0 := by
  rw [q11EdgeS003G002082E0U_exact]
  exact q11EdgeS003G002082E0AtU_exact

end Li2Lean.P0.Q11Data
end
