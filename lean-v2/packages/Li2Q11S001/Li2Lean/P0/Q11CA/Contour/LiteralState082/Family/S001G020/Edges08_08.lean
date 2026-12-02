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
def q11EdgeS001G020082P08U : Rat := ((5766903564525647256991 : Rat) / 5010781627963400045000)
def q11EdgeS001G020082P08LogArgument : Rat := ((33539876398552947055695248670630162398374081 : Rat) / 25107932523135541619802086076706002025000000)
def q11EdgeS001G020082P08AtanArgument : Rat := ((5766903564525647256991 : Rat) / 531695096850000000000)
theorem q11EdgeS001G020082P08U_exact : q11EdgeS001G020082X - pinnedEdge 8 = q11EdgeS001G020082P08U := by
  have hBridge1 : q11EdgeS001G020082X = N3.frac (12030380599479897313241) (5010781627963400045000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030380599479897313241 : Int) * 32 - (40 : Int) * 5010781627963400045000) * (5010781627963400045000 : Int) = (5766903564525647256991 : Int) * 5010781627963400045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G020082X - pinnedEdge 8) = N3.frac (5766903564525647256991) (5010781627963400045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G020082P08U = N3.frac (5766903564525647256991) (5010781627963400045000) := rfl
  have hInt9 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5766903564525647256991 : Int) * 5010781627963400045000 = (5766903564525647256991 : Int) * 5010781627963400045000 := rfl
  have hBridge12 : (q11EdgeS001G020082X - pinnedEdge 8) = q11EdgeS001G020082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G020082P08LogArgument_exact : q11EdgeS001G020082P08U ^ 2 + q11EdgeS001G020082Y ^ 2 = q11EdgeS001G020082P08LogArgument := by
  have hBridge1 : q11EdgeS001G020082P08U = N3.frac (5766903564525647256991) (5010781627963400045000) := rfl
  have hInt2 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5766903564525647256991 : Int) * (5766903564525647256991 : Int) * (25107932523135541619802086076706002025000000 : Int) = (33257176722538616175772748670630162398374081 : Int) * 5010781627963400045000 * 5010781627963400045000 := rfl
  have hBridge6 : (q11EdgeS001G020082P08U * q11EdgeS001G020082P08U) = N3.frac (33257176722538616175772748670630162398374081) (25107932523135541619802086076706002025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P08U ^ 2) = (q11EdgeS001G020082P08U * q11EdgeS001G020082P08U) := pow_two q11EdgeS001G020082P08U
  have hBridge8 : (q11EdgeS001G020082P08U ^ 2) = N3.frac (33257176722538616175772748670630162398374081) (25107932523135541619802086076706002025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((33257176722538616175772748670630162398374081 : Int) * 1004317300925421664792083443068240081 + (11307987040573235196900000000000000 : Int) * 25107932523135541619802086076706002025000000) * (25107932523135541619802086076706002025000000 : Int) = (33539876398552947055695248670630162398374081 : Int) * 25107932523135541619802086076706002025000000 * 1004317300925421664792083443068240081 := rfl
  have hBridge21 : ((q11EdgeS001G020082P08U ^ 2) + (q11EdgeS001G020082Y ^ 2)) = N3.frac (33539876398552947055695248670630162398374081) (25107932523135541619802086076706002025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G020082P08LogArgument = N3.frac (33539876398552947055695248670630162398374081) (25107932523135541619802086076706002025000000) := rfl
  have hInt23 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33539876398552947055695248670630162398374081 : Int) * 25107932523135541619802086076706002025000000 = (33539876398552947055695248670630162398374081 : Int) * 25107932523135541619802086076706002025000000 := rfl
  have hBridge26 : ((q11EdgeS001G020082P08U ^ 2) + (q11EdgeS001G020082Y ^ 2)) = q11EdgeS001G020082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G020082P08AtanArgument_exact : q11EdgeS001G020082P08U / q11EdgeS001G020082Y = q11EdgeS001G020082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G020082P08U = N3.frac (5766903564525647256991) (5010781627963400045000) := rfl
  have hBridge2 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (106339019370000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5766903564525647256991 : Int) * 1002156325592680009 * (531695096850000000000 : Int) = (5766903564525647256991 : Int) * 5010781627963400045000 * (106339019370000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G020082P08U / q11EdgeS001G020082Y) = N3.frac (5766903564525647256991) (531695096850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G020082P08AtanArgument = N3.frac (5766903564525647256991) (531695096850000000000) := rfl
  have hInt10 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5766903564525647256991 : Int) * 531695096850000000000 = (5766903564525647256991 : Int) * 531695096850000000000 := rfl
  have hBridge13 : (q11EdgeS001G020082P08U / q11EdgeS001G020082Y) = q11EdgeS001G020082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G020082P08LogK : Int := 1
def q11EdgeS001G020082P08LogDown : Rat := ((91797393265 : Rat) / 137438953472)
def q11EdgeS001G020082P08LogUp : Rat := ((734379146121 : Rat) / 1099511627776)
def q11EdgeS001G020082P08LogY : Rat := ((-45641560207 : Rat) / 229236346737)
theorem q11EdgeS001G020082P08LogK_exact : logRed q11EdgeS001G020082P08LogArgument = q11EdgeS001G020082P08LogK := by
  have hBridge1 : q11EdgeS001G020082P08LogArgument = N3.frac (33539876398552947055695248670630162398374081) (25107932523135541619802086076706002025000000) := rfl
  have hInt2 : (25107932523135541619802086076706002025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10665923567244168157321406251386325436320321 : Int) * 33539876398552947055695248670630162398374081 + (-14247838120169826037817884233815435961939276 : Int) * 25107932523135541619802086076706002025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G020082P08LogArgument.num = (33539876398552947055695248670630162398374081 : Int) ∧ q11EdgeS001G020082P08LogArgument.den = (25107932523135541619802086076706002025000000 : Nat) := N3.canonical hInt2 (10665923567244168157321406251386325436320321) (-14247838120169826037817884233815435961939276) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33539876398552947055695248670630162398374081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33539876398552947055695248670630162398374081 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33539876398552947055695248670630162398374081 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25107932523135541619802086076706002025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25107932523135541619802086076706002025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25107932523135541619802086076706002025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33539876398552947055695248670630162398374081 : Int) * 1 * (25107932523135541619802086076706002025000000 : Int) = (33539876398552947055695248670630162398374081 : Int) * 25107932523135541619802086076706002025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G020082P08LogArgument / pow2z (0 : Int)) = N3.frac (33539876398552947055695248670630162398374081) (25107932523135541619802086076706002025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25107932523135541619802086076706002025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25107932523135541619802086076706002024999999 rfl
  have hInt41 : (4 : Int) * 25107932523135541619802086076706002025000000 < (33539876398552947055695248670630162398374081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187899103116674687877401705066479095122242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G020082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G020082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G020082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33539876398552947055695248670630162398374081 : Int) - (Nat.log2 25107932523135541619802086076706002025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G020082P08LogArgument (0) he hBridge42
theorem q11EdgeS001G020082P08LogDown_exact : rdn (q11EdgeS001G020082P08LogArgument / pow2z q11EdgeS001G020082P08LogK) = q11EdgeS001G020082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G020082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G020082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G020082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P08LogArgument = N3.frac (33539876398552947055695248670630162398374081) (25107932523135541619802086076706002025000000) := rfl
  have hInt10 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50215865046271083239604172153412004050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33539876398552947055695248670630162398374081 : Int) * 1 * (50215865046271083239604172153412004050000000 : Int) = (33539876398552947055695248670630162398374081 : Int) * 25107932523135541619802086076706002025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P08LogArgument / pow2z q11EdgeS001G020082P08LogK) = N3.frac (33539876398552947055695248670630162398374081) (50215865046271083239604172153412004050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50215865046271083239604172153412004050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734379146120 : Int) * 50215865046271083239604172153412004050000000 ≤ (33539876398552947055695248670630162398374081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21082948581474084421480763522532190078073856 rfl
  have hInt18 : (33539876398552947055695248670630162398374081 : Int) * 1099511627776 < ((734379146120 : Int)+1) * 50215865046271083239604172153412004050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29132916464796998818123408630879813971926143 rfl
  have hBridge19 : (rdn (q11EdgeS001G020082P08LogArgument / pow2z q11EdgeS001G020082P08LogK)) = N3.frac (734379146120) 1099511627776 := root129_rdn_cert (734379146120 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G020082P08LogDown = N3.frac (91797393265) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734379146120 : Int) * 137438953472 = (91797393265 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G020082P08LogArgument / pow2z q11EdgeS001G020082P08LogK)) = q11EdgeS001G020082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G020082P08LogUp_exact : rup (q11EdgeS001G020082P08LogArgument / pow2z q11EdgeS001G020082P08LogK) = q11EdgeS001G020082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G020082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G020082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G020082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P08LogArgument = N3.frac (33539876398552947055695248670630162398374081) (25107932523135541619802086076706002025000000) := rfl
  have hInt10 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50215865046271083239604172153412004050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33539876398552947055695248670630162398374081 : Int) * 1 * (50215865046271083239604172153412004050000000 : Int) = (33539876398552947055695248670630162398374081 : Int) * 25107932523135541619802086076706002025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P08LogArgument / pow2z q11EdgeS001G020082P08LogK) = N3.frac (33539876398552947055695248670630162398374081) (50215865046271083239604172153412004050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50215865046271083239604172153412004050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734379146121 : Int)-1) * 50215865046271083239604172153412004050000000 < (33539876398552947055695248670630162398374081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21082948581474084421480763522532190078073855 rfl
  have hInt18 : (33539876398552947055695248670630162398374081 : Int) * 1099511627776 ≤ (734379146121 : Int) * 50215865046271083239604172153412004050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29132916464796998818123408630879813971926144 rfl
  have hBridge19 : (rup (q11EdgeS001G020082P08LogArgument / pow2z q11EdgeS001G020082P08LogK)) = N3.frac (734379146121) 1099511627776 := root129_rup_cert (734379146121 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G020082P08LogUp = N3.frac (734379146121) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734379146121 : Int) * 1099511627776 = (734379146121 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G020082P08LogArgument / pow2z q11EdgeS001G020082P08LogK)) = q11EdgeS001G020082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G020082P08LogY_exact : logCoordinate q11EdgeS001G020082P08LogDown = q11EdgeS001G020082P08LogY := by
  have hBridge1 : q11EdgeS001G020082P08LogDown = N3.frac (91797393265) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((91797393265 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-45641560207 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS001G020082P08LogDown - (1 : Rat)) = N3.frac (-45641560207) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((91797393265 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (229236346737 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS001G020082P08LogDown + (1 : Rat)) = N3.frac (229236346737) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (229236346737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (229236346737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-45641560207 : Int) * 137438953472 * (229236346737 : Int) = (-45641560207 : Int) * 137438953472 * (229236346737 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G020082P08LogDown - (1 : Rat)) / (q11EdgeS001G020082P08LogDown + (1 : Rat))) = N3.frac (-45641560207) (229236346737) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G020082P08LogDown = ((q11EdgeS001G020082P08LogDown - (1 : Rat)) / (q11EdgeS001G020082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G020082P08LogDown = N3.frac (-45641560207) (229236346737) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G020082P08LogY = N3.frac (-45641560207) (229236346737) := rfl
  have hInt23 : (229236346737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (229236346737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-45641560207 : Int) * 229236346737 = (-45641560207 : Int) * 229236346737 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G020082P08LogDown = q11EdgeS001G020082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G020082P08LogH0 : Rat := ((156363473038431438839304857601416282556054603533059182324144555631724617248311279096550456555350257205472043653466508 : Rat) / 154274986064780292262371146498698143743743984982955579152333933350873649187160919086998711118887902636350856564336865)
def q11EdgeS001G020082P08LogH1 : Rat := ((1002561001537819501380258599725434692627011751593847035018085459673445354217794063706433655307 : Rat) / 2935814144810268740061947236185296906042981726379704385341656698964325248695223346044011747585)
def q11EdgeS001G020082P08LogH2 : Rat := ((11500018430041136181214413122419988097849975307498399593918504118894688 : Rat) / 55867804060270126464994133919633853264734908171525421746988447974706465)
def q11EdgeS001G020082P08LogH3 : Rat := ((31342659119067959302815907795594376580032951671 : Rat) / 212630049217127677823677590743890669291671421197)
def q11EdgeS001G020082P08LogH4 : Rat := ((66310077497972205440500 : Rat) / 578042329318586996018859)
def q11EdgeS001G020082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G020082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G020082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G020082P08LogP1 : Rat := ((2083152018129205882849 : Rat) / 52549302665326090547169)
def q11EdgeS001G020082P08LogP2 : Rat := ((4339522330635783315205426038726789512356801 : Rat) / 2761429210612047763943864814855722977813914561)
def q11EdgeS001G020082P08LogP3 : Rat := ((9039884700780687049953659799835238840456173642025872667894406049 : Rat) / 145111179377325003805179568622425592895415345900066030511658306427809)
def q11EdgeS001G020082P08LogP4 : Rat := ((18831454058086620687154970088330297836984570822066521229645672338840712593469530953601 : Rat) / 7625491285221477246914148665416355600111640847739491909978329088219026619987593106607822721)
def q11EdgeS001G020082P08LogP5 : Rat := ((39228781525410567750152888171833743133996347387194499186832694323705380385636159971330890695659950060689249 : Rat) / 400714249518909850032132848048566607126607753202482023772295930781489997888729659966230418490617928925586640426849)
def q11EdgeS001G020082P08LogP6 : Rat := ((81719515403408731837337922137036624341047083861139538509253645913515139253947289519746255225995451072542295145537087546487790401 : Rat) / 21057254380278193479072345515601943189960512216576908273532738983765202324256994117116612449989801401214048086007278993113692646128540481)
theorem q11EdgeS001G020082P08LogH6_exact : hsum (q11EdgeS001G020082P08LogY ^ 2) 6 0 = q11EdgeS001G020082P08LogH6 := by
  have hBridge1 : q11EdgeS001G020082P08LogY = N3.frac (-45641560207) (229236346737) := rfl
  have hInt2 : (229236346737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229236346737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52549302665326090547169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45641560207 : Int) * (-45641560207 : Int) * (52549302665326090547169 : Int) = (2083152018129205882849 : Int) * 229236346737 * 229236346737 := rfl
  have hBridge6 : (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogY) = N3.frac (2083152018129205882849) (52549302665326090547169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P08LogY ^ 2) = (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogY) := pow_two q11EdgeS001G020082P08LogY
  have hBridge8 : (q11EdgeS001G020082P08LogY ^ 2) = N3.frac (2083152018129205882849) (52549302665326090547169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G020082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G020082P08LogH5_exact : hsum (q11EdgeS001G020082P08LogY ^ 2) 5 1 = q11EdgeS001G020082P08LogH5 := by
  have hBridge1 : q11EdgeS001G020082P08LogY = N3.frac (-45641560207) (229236346737) := rfl
  have hInt2 : (229236346737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229236346737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52549302665326090547169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45641560207 : Int) * (-45641560207 : Int) * (52549302665326090547169 : Int) = (2083152018129205882849 : Int) * 229236346737 * 229236346737 := rfl
  have hBridge6 : (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogY) = N3.frac (2083152018129205882849) (52549302665326090547169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P08LogY ^ 2) = (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogY) := pow_two q11EdgeS001G020082P08LogY
  have hBridge8 : (q11EdgeS001G020082P08LogY ^ 2) = N3.frac (2083152018129205882849) (52549302665326090547169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (52549302665326090547169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2083152018129205882849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 52549302665326090547169 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G020082P08LogY ^ 2) * q11EdgeS001G020082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G020082P08LogY ^ 2) * q11EdgeS001G020082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G020082P08LogY ^ 2) * q11EdgeS001G020082P08LogH6)) = q11EdgeS001G020082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P08LogY ^ 2) 5 0 q11EdgeS001G020082P08LogH6 q11EdgeS001G020082P08LogH5 q11EdgeS001G020082P08LogH6_exact hBridge32
theorem q11EdgeS001G020082P08LogH4_exact : hsum (q11EdgeS001G020082P08LogY ^ 2) 4 2 = q11EdgeS001G020082P08LogH4 := by
  have hBridge1 : q11EdgeS001G020082P08LogY = N3.frac (-45641560207) (229236346737) := rfl
  have hInt2 : (229236346737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229236346737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52549302665326090547169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45641560207 : Int) * (-45641560207 : Int) * (52549302665326090547169 : Int) = (2083152018129205882849 : Int) * 229236346737 * 229236346737 := rfl
  have hBridge6 : (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogY) = N3.frac (2083152018129205882849) (52549302665326090547169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P08LogY ^ 2) = (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogY) := pow_two q11EdgeS001G020082P08LogY
  have hBridge8 : (q11EdgeS001G020082P08LogY ^ 2) = N3.frac (2083152018129205882849) (52549302665326090547169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P08LogH4 = N3.frac (66310077497972205440500) (578042329318586996018859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (52549302665326090547169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (578042329318586996018859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2083152018129205882849 : Int) * (1 : Int) * (578042329318586996018859 : Int) = (2083152018129205882849 : Int) * 52549302665326090547169 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G020082P08LogY ^ 2) * q11EdgeS001G020082P08LogH5) = N3.frac (2083152018129205882849) (578042329318586996018859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (578042329318586996018859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (578042329318586996018859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 578042329318586996018859 + (2083152018129205882849 : Int) * 9) * (578042329318586996018859 : Int) = (66310077497972205440500 : Int) * 9 * 578042329318586996018859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G020082P08LogY ^ 2) * q11EdgeS001G020082P08LogH5)) = N3.frac (66310077497972205440500) (578042329318586996018859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (578042329318586996018859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (578042329318586996018859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (66310077497972205440500 : Int) * 578042329318586996018859 = (66310077497972205440500 : Int) * 578042329318586996018859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G020082P08LogY ^ 2) * q11EdgeS001G020082P08LogH5)) = q11EdgeS001G020082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P08LogY ^ 2) 4 1 q11EdgeS001G020082P08LogH5 q11EdgeS001G020082P08LogH4 q11EdgeS001G020082P08LogH5_exact hBridge32
theorem q11EdgeS001G020082P08LogH3_exact : hsum (q11EdgeS001G020082P08LogY ^ 2) 3 3 = q11EdgeS001G020082P08LogH3 := by
  have hBridge1 : q11EdgeS001G020082P08LogY = N3.frac (-45641560207) (229236346737) := rfl
  have hInt2 : (229236346737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229236346737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52549302665326090547169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45641560207 : Int) * (-45641560207 : Int) * (52549302665326090547169 : Int) = (2083152018129205882849 : Int) * 229236346737 * 229236346737 := rfl
  have hBridge6 : (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogY) = N3.frac (2083152018129205882849) (52549302665326090547169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P08LogY ^ 2) = (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogY) := pow_two q11EdgeS001G020082P08LogY
  have hBridge8 : (q11EdgeS001G020082P08LogY ^ 2) = N3.frac (2083152018129205882849) (52549302665326090547169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P08LogH3 = N3.frac (31342659119067959302815907795594376580032951671) (212630049217127677823677590743890669291671421197) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P08LogH4 = N3.frac (66310077497972205440500) (578042329318586996018859) := rfl
  have hInt19 : (52549302665326090547169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (578042329318586996018859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30375721316732525403382512963412952755953060171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2083152018129205882849 : Int) * (66310077497972205440500 : Int) * (30375721316732525403382512963412952755953060171 : Int) = (138133971762204842776199261740203403439984500 : Int) * 52549302665326090547169 * 578042329318586996018859 := rfl
  have hBridge23 : ((q11EdgeS001G020082P08LogY ^ 2) * q11EdgeS001G020082P08LogH4) = N3.frac (138133971762204842776199261740203403439984500) (30375721316732525403382512963412952755953060171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30375721316732525403382512963412952755953060171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (212630049217127677823677590743890669291671421197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 30375721316732525403382512963412952755953060171 + (138133971762204842776199261740203403439984500 : Int) * 7) * (212630049217127677823677590743890669291671421197 : Int) = (31342659119067959302815907795594376580032951671 : Int) * 7 * 30375721316732525403382512963412952755953060171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G020082P08LogY ^ 2) * q11EdgeS001G020082P08LogH4)) = N3.frac (31342659119067959302815907795594376580032951671) (212630049217127677823677590743890669291671421197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (212630049217127677823677590743890669291671421197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (212630049217127677823677590743890669291671421197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31342659119067959302815907795594376580032951671 : Int) * 212630049217127677823677590743890669291671421197 = (31342659119067959302815907795594376580032951671 : Int) * 212630049217127677823677590743890669291671421197 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G020082P08LogY ^ 2) * q11EdgeS001G020082P08LogH4)) = q11EdgeS001G020082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P08LogY ^ 2) 3 2 q11EdgeS001G020082P08LogH4 q11EdgeS001G020082P08LogH3 q11EdgeS001G020082P08LogH4_exact hBridge32
theorem q11EdgeS001G020082P08LogH2_exact : hsum (q11EdgeS001G020082P08LogY ^ 2) 2 4 = q11EdgeS001G020082P08LogH2 := by
  have hBridge1 : q11EdgeS001G020082P08LogY = N3.frac (-45641560207) (229236346737) := rfl
  have hInt2 : (229236346737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229236346737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52549302665326090547169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45641560207 : Int) * (-45641560207 : Int) * (52549302665326090547169 : Int) = (2083152018129205882849 : Int) * 229236346737 * 229236346737 := rfl
  have hBridge6 : (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogY) = N3.frac (2083152018129205882849) (52549302665326090547169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P08LogY ^ 2) = (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogY) := pow_two q11EdgeS001G020082P08LogY
  have hBridge8 : (q11EdgeS001G020082P08LogY ^ 2) = N3.frac (2083152018129205882849) (52549302665326090547169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P08LogH2 = N3.frac (11500018430041136181214413122419988097849975307498399593918504118894688) (55867804060270126464994133919633853264734908171525421746988447974706465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P08LogH3 = N3.frac (31342659119067959302815907795594376580032951671) (212630049217127677823677590743890669291671421197) := rfl
  have hInt19 : (52549302665326090547169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (212630049217127677823677590743890669291671421197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11173560812054025292998826783926770652946981634305084349397689594941293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2083152018129205882849 : Int) * (31342659119067959302815907795594376580032951671 : Int) * (11173560812054025292998826783926770652946981634305084349397689594941293 : Int) = (65291523597422177643117267698643488980598734638663048904162904790679 : Int) * 52549302665326090547169 * 212630049217127677823677590743890669291671421197 := rfl
  have hBridge23 : ((q11EdgeS001G020082P08LogY ^ 2) * q11EdgeS001G020082P08LogH3) = N3.frac (65291523597422177643117267698643488980598734638663048904162904790679) (11173560812054025292998826783926770652946981634305084349397689594941293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11173560812054025292998826783926770652946981634305084349397689594941293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55867804060270126464994133919633853264734908171525421746988447974706465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11173560812054025292998826783926770652946981634305084349397689594941293 + (65291523597422177643117267698643488980598734638663048904162904790679 : Int) * 5) * (55867804060270126464994133919633853264734908171525421746988447974706465 : Int) = (11500018430041136181214413122419988097849975307498399593918504118894688 : Int) * 5 * 11173560812054025292998826783926770652946981634305084349397689594941293 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G020082P08LogY ^ 2) * q11EdgeS001G020082P08LogH3)) = N3.frac (11500018430041136181214413122419988097849975307498399593918504118894688) (55867804060270126464994133919633853264734908171525421746988447974706465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55867804060270126464994133919633853264734908171525421746988447974706465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55867804060270126464994133919633853264734908171525421746988447974706465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11500018430041136181214413122419988097849975307498399593918504118894688 : Int) * 55867804060270126464994133919633853264734908171525421746988447974706465 = (11500018430041136181214413122419988097849975307498399593918504118894688 : Int) * 55867804060270126464994133919633853264734908171525421746988447974706465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G020082P08LogY ^ 2) * q11EdgeS001G020082P08LogH3)) = q11EdgeS001G020082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P08LogY ^ 2) 2 3 q11EdgeS001G020082P08LogH3 q11EdgeS001G020082P08LogH2 q11EdgeS001G020082P08LogH3_exact hBridge32
theorem q11EdgeS001G020082P08LogH1_exact : hsum (q11EdgeS001G020082P08LogY ^ 2) 1 5 = q11EdgeS001G020082P08LogH1 := by
  have hBridge1 : q11EdgeS001G020082P08LogY = N3.frac (-45641560207) (229236346737) := rfl
  have hInt2 : (229236346737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229236346737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52549302665326090547169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45641560207 : Int) * (-45641560207 : Int) * (52549302665326090547169 : Int) = (2083152018129205882849 : Int) * 229236346737 * 229236346737 := rfl
  have hBridge6 : (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogY) = N3.frac (2083152018129205882849) (52549302665326090547169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P08LogY ^ 2) = (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogY) := pow_two q11EdgeS001G020082P08LogY
  have hBridge8 : (q11EdgeS001G020082P08LogY ^ 2) = N3.frac (2083152018129205882849) (52549302665326090547169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P08LogH1 = N3.frac (1002561001537819501380258599725434692627011751593847035018085459673445354217794063706433655307) (2935814144810268740061947236185296906042981726379704385341656698964325248695223346044011747585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P08LogH2 = N3.frac (11500018430041136181214413122419988097849975307498399593918504118894688) (55867804060270126464994133919633853264734908171525421746988447974706465) := rfl
  have hInt19 : (52549302665326090547169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55867804060270126464994133919633853264734908171525421746988447974706465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2935814144810268740061947236185296906042981726379704385341656698964325248695223346044011747585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2083152018129205882849 : Int) * (11500018430041136181214413122419988097849975307498399593918504118894688 : Int) * (2935814144810268740061947236185296906042981726379704385341656698964325248695223346044011747585 : Int) = (23956286601063254692942854330335723946017842800612239904199893352003604652719615025096406112 : Int) * 52549302665326090547169 * 55867804060270126464994133919633853264734908171525421746988447974706465 := rfl
  have hBridge23 : ((q11EdgeS001G020082P08LogY ^ 2) * q11EdgeS001G020082P08LogH2) = N3.frac (23956286601063254692942854330335723946017842800612239904199893352003604652719615025096406112) (2935814144810268740061947236185296906042981726379704385341656698964325248695223346044011747585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2935814144810268740061947236185296906042981726379704385341656698964325248695223346044011747585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2935814144810268740061947236185296906042981726379704385341656698964325248695223346044011747585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2935814144810268740061947236185296906042981726379704385341656698964325248695223346044011747585 + (23956286601063254692942854330335723946017842800612239904199893352003604652719615025096406112 : Int) * 3) * (2935814144810268740061947236185296906042981726379704385341656698964325248695223346044011747585 : Int) = (1002561001537819501380258599725434692627011751593847035018085459673445354217794063706433655307 : Int) * 3 * 2935814144810268740061947236185296906042981726379704385341656698964325248695223346044011747585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G020082P08LogY ^ 2) * q11EdgeS001G020082P08LogH2)) = N3.frac (1002561001537819501380258599725434692627011751593847035018085459673445354217794063706433655307) (2935814144810268740061947236185296906042981726379704385341656698964325248695223346044011747585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2935814144810268740061947236185296906042981726379704385341656698964325248695223346044011747585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2935814144810268740061947236185296906042981726379704385341656698964325248695223346044011747585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1002561001537819501380258599725434692627011751593847035018085459673445354217794063706433655307 : Int) * 2935814144810268740061947236185296906042981726379704385341656698964325248695223346044011747585 = (1002561001537819501380258599725434692627011751593847035018085459673445354217794063706433655307 : Int) * 2935814144810268740061947236185296906042981726379704385341656698964325248695223346044011747585 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G020082P08LogY ^ 2) * q11EdgeS001G020082P08LogH2)) = q11EdgeS001G020082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P08LogY ^ 2) 1 4 q11EdgeS001G020082P08LogH2 q11EdgeS001G020082P08LogH1 q11EdgeS001G020082P08LogH2_exact hBridge32
theorem q11EdgeS001G020082P08LogH0_exact : hsum (q11EdgeS001G020082P08LogY ^ 2) 0 6 = q11EdgeS001G020082P08LogH0 := by
  have hBridge1 : q11EdgeS001G020082P08LogY = N3.frac (-45641560207) (229236346737) := rfl
  have hInt2 : (229236346737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229236346737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52549302665326090547169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45641560207 : Int) * (-45641560207 : Int) * (52549302665326090547169 : Int) = (2083152018129205882849 : Int) * 229236346737 * 229236346737 := rfl
  have hBridge6 : (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogY) = N3.frac (2083152018129205882849) (52549302665326090547169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P08LogY ^ 2) = (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogY) := pow_two q11EdgeS001G020082P08LogY
  have hBridge8 : (q11EdgeS001G020082P08LogY ^ 2) = N3.frac (2083152018129205882849) (52549302665326090547169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P08LogH0 = N3.frac (156363473038431438839304857601416282556054603533059182324144555631724617248311279096550456555350257205472043653466508) (154274986064780292262371146498698143743743984982955579152333933350873649187160919086998711118887902636350856564336865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P08LogH1 = N3.frac (1002561001537819501380258599725434692627011751593847035018085459673445354217794063706433655307) (2935814144810268740061947236185296906042981726379704385341656698964325248695223346044011747585) := rfl
  have hInt19 : (52549302665326090547169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2935814144810268740061947236185296906042981726379704385341656698964325248695223346044011747585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (154274986064780292262371146498698143743743984982955579152333933350873649187160919086998711118887902636350856564336865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2083152018129205882849 : Int) * (1002561001537819501380258599725434692627011751593847035018085459673445354217794063706433655307 : Int) * (154274986064780292262371146498698143743743984982955579152333933350873649187160919086998711118887902636350856564336865 : Int) = (2088486973651146576933711102718138812310618550103603171810622280850968061150360009551745436462354569121187089129643 : Int) * 52549302665326090547169 * 2935814144810268740061947236185296906042981726379704385341656698964325248695223346044011747585 := rfl
  have hBridge23 : ((q11EdgeS001G020082P08LogY ^ 2) * q11EdgeS001G020082P08LogH1) = N3.frac (2088486973651146576933711102718138812310618550103603171810622280850968061150360009551745436462354569121187089129643) (154274986064780292262371146498698143743743984982955579152333933350873649187160919086998711118887902636350856564336865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (154274986064780292262371146498698143743743984982955579152333933350873649187160919086998711118887902636350856564336865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (154274986064780292262371146498698143743743984982955579152333933350873649187160919086998711118887902636350856564336865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 154274986064780292262371146498698143743743984982955579152333933350873649187160919086998711118887902636350856564336865 + (2088486973651146576933711102718138812310618550103603171810622280850968061150360009551745436462354569121187089129643 : Int) * 1) * (154274986064780292262371146498698143743743984982955579152333933350873649187160919086998711118887902636350856564336865 : Int) = (156363473038431438839304857601416282556054603533059182324144555631724617248311279096550456555350257205472043653466508 : Int) * 1 * 154274986064780292262371146498698143743743984982955579152333933350873649187160919086998711118887902636350856564336865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G020082P08LogY ^ 2) * q11EdgeS001G020082P08LogH1)) = N3.frac (156363473038431438839304857601416282556054603533059182324144555631724617248311279096550456555350257205472043653466508) (154274986064780292262371146498698143743743984982955579152333933350873649187160919086998711118887902636350856564336865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (154274986064780292262371146498698143743743984982955579152333933350873649187160919086998711118887902636350856564336865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (154274986064780292262371146498698143743743984982955579152333933350873649187160919086998711118887902636350856564336865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (156363473038431438839304857601416282556054603533059182324144555631724617248311279096550456555350257205472043653466508 : Int) * 154274986064780292262371146498698143743743984982955579152333933350873649187160919086998711118887902636350856564336865 = (156363473038431438839304857601416282556054603533059182324144555631724617248311279096550456555350257205472043653466508 : Int) * 154274986064780292262371146498698143743743984982955579152333933350873649187160919086998711118887902636350856564336865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G020082P08LogY ^ 2) * q11EdgeS001G020082P08LogH1)) = q11EdgeS001G020082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P08LogY ^ 2) 0 5 q11EdgeS001G020082P08LogH1 q11EdgeS001G020082P08LogH0 q11EdgeS001G020082P08LogH1_exact hBridge32
theorem q11EdgeS001G020082P08LogP0_exact : (q11EdgeS001G020082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G020082P08LogP0 := by
  have hBridge1 : q11EdgeS001G020082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G020082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G020082P08LogP1_exact : (q11EdgeS001G020082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G020082P08LogP1 := by
  have hBridge1 : q11EdgeS001G020082P08LogP1 = N3.frac (2083152018129205882849) (52549302665326090547169) := rfl
  have hBridge2 : q11EdgeS001G020082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G020082P08LogY = N3.frac (-45641560207) (229236346737) := rfl
  have hInt4 : (229236346737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229236346737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52549302665326090547169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45641560207 : Int) * (-45641560207 : Int) * (52549302665326090547169 : Int) = (2083152018129205882849 : Int) * 229236346737 * 229236346737 := rfl
  have hBridge8 : (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogY) = N3.frac (2083152018129205882849) (52549302665326090547169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P08LogY ^ 2) = (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogY) := pow_two q11EdgeS001G020082P08LogY
  have hBridge10 : (q11EdgeS001G020082P08LogY ^ 2) = N3.frac (2083152018129205882849) (52549302665326090547169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52549302665326090547169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52549302665326090547169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2083152018129205882849 : Int) * (52549302665326090547169 : Int) = (2083152018129205882849 : Int) * 1 * 52549302665326090547169 := rfl
  have hBridge15 : (q11EdgeS001G020082P08LogP0 * (q11EdgeS001G020082P08LogY ^ 2)) = N3.frac (2083152018129205882849) (52549302665326090547169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52549302665326090547169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52549302665326090547169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2083152018129205882849 : Int) * 52549302665326090547169 = (2083152018129205882849 : Int) * 52549302665326090547169 := rfl
  have hBridge19 : (q11EdgeS001G020082P08LogP0 * (q11EdgeS001G020082P08LogY ^ 2)) = q11EdgeS001G020082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P08LogY ^ 2) 0 q11EdgeS001G020082P08LogP0 q11EdgeS001G020082P08LogP1 q11EdgeS001G020082P08LogP0_exact hBridge19
theorem q11EdgeS001G020082P08LogP2_exact : (q11EdgeS001G020082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G020082P08LogP2 := by
  have hBridge1 : q11EdgeS001G020082P08LogP2 = N3.frac (4339522330635783315205426038726789512356801) (2761429210612047763943864814855722977813914561) := rfl
  have hBridge2 : q11EdgeS001G020082P08LogP1 = N3.frac (2083152018129205882849) (52549302665326090547169) := rfl
  have hBridge3 : q11EdgeS001G020082P08LogY = N3.frac (-45641560207) (229236346737) := rfl
  have hInt4 : (229236346737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229236346737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52549302665326090547169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45641560207 : Int) * (-45641560207 : Int) * (52549302665326090547169 : Int) = (2083152018129205882849 : Int) * 229236346737 * 229236346737 := rfl
  have hBridge8 : (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogY) = N3.frac (2083152018129205882849) (52549302665326090547169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P08LogY ^ 2) = (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogY) := pow_two q11EdgeS001G020082P08LogY
  have hBridge10 : (q11EdgeS001G020082P08LogY ^ 2) = N3.frac (2083152018129205882849) (52549302665326090547169) := hBridge9.trans hBridge8
  have hInt11 : (52549302665326090547169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52549302665326090547169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2761429210612047763943864814855722977813914561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2083152018129205882849 : Int) * (2083152018129205882849 : Int) * (2761429210612047763943864814855722977813914561 : Int) = (4339522330635783315205426038726789512356801 : Int) * 52549302665326090547169 * 52549302665326090547169 := rfl
  have hBridge15 : (q11EdgeS001G020082P08LogP1 * (q11EdgeS001G020082P08LogY ^ 2)) = N3.frac (4339522330635783315205426038726789512356801) (2761429210612047763943864814855722977813914561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2761429210612047763943864814855722977813914561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2761429210612047763943864814855722977813914561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4339522330635783315205426038726789512356801 : Int) * 2761429210612047763943864814855722977813914561 = (4339522330635783315205426038726789512356801 : Int) * 2761429210612047763943864814855722977813914561 := rfl
  have hBridge19 : (q11EdgeS001G020082P08LogP1 * (q11EdgeS001G020082P08LogY ^ 2)) = q11EdgeS001G020082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P08LogY ^ 2) 1 q11EdgeS001G020082P08LogP1 q11EdgeS001G020082P08LogP2 q11EdgeS001G020082P08LogP1_exact hBridge19
theorem q11EdgeS001G020082P08LogP3_exact : (q11EdgeS001G020082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G020082P08LogP3 := by
  have hBridge1 : q11EdgeS001G020082P08LogP3 = N3.frac (9039884700780687049953659799835238840456173642025872667894406049) (145111179377325003805179568622425592895415345900066030511658306427809) := rfl
  have hBridge2 : q11EdgeS001G020082P08LogP2 = N3.frac (4339522330635783315205426038726789512356801) (2761429210612047763943864814855722977813914561) := rfl
  have hBridge3 : q11EdgeS001G020082P08LogY = N3.frac (-45641560207) (229236346737) := rfl
  have hInt4 : (229236346737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229236346737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52549302665326090547169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45641560207 : Int) * (-45641560207 : Int) * (52549302665326090547169 : Int) = (2083152018129205882849 : Int) * 229236346737 * 229236346737 := rfl
  have hBridge8 : (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogY) = N3.frac (2083152018129205882849) (52549302665326090547169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P08LogY ^ 2) = (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogY) := pow_two q11EdgeS001G020082P08LogY
  have hBridge10 : (q11EdgeS001G020082P08LogY ^ 2) = N3.frac (2083152018129205882849) (52549302665326090547169) := hBridge9.trans hBridge8
  have hInt11 : (2761429210612047763943864814855722977813914561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52549302665326090547169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (145111179377325003805179568622425592895415345900066030511658306427809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4339522330635783315205426038726789512356801 : Int) * (2083152018129205882849 : Int) * (145111179377325003805179568622425592895415345900066030511658306427809 : Int) = (9039884700780687049953659799835238840456173642025872667894406049 : Int) * 2761429210612047763943864814855722977813914561 * 52549302665326090547169 := rfl
  have hBridge15 : (q11EdgeS001G020082P08LogP2 * (q11EdgeS001G020082P08LogY ^ 2)) = N3.frac (9039884700780687049953659799835238840456173642025872667894406049) (145111179377325003805179568622425592895415345900066030511658306427809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (145111179377325003805179568622425592895415345900066030511658306427809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (145111179377325003805179568622425592895415345900066030511658306427809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9039884700780687049953659799835238840456173642025872667894406049 : Int) * 145111179377325003805179568622425592895415345900066030511658306427809 = (9039884700780687049953659799835238840456173642025872667894406049 : Int) * 145111179377325003805179568622425592895415345900066030511658306427809 := rfl
  have hBridge19 : (q11EdgeS001G020082P08LogP2 * (q11EdgeS001G020082P08LogY ^ 2)) = q11EdgeS001G020082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P08LogY ^ 2) 2 q11EdgeS001G020082P08LogP2 q11EdgeS001G020082P08LogP3 q11EdgeS001G020082P08LogP2_exact hBridge19
theorem q11EdgeS001G020082P08LogP4_exact : (q11EdgeS001G020082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G020082P08LogP4 := by
  have hBridge1 : q11EdgeS001G020082P08LogP4 = N3.frac (18831454058086620687154970088330297836984570822066521229645672338840712593469530953601) (7625491285221477246914148665416355600111640847739491909978329088219026619987593106607822721) := rfl
  have hBridge2 : q11EdgeS001G020082P08LogP3 = N3.frac (9039884700780687049953659799835238840456173642025872667894406049) (145111179377325003805179568622425592895415345900066030511658306427809) := rfl
  have hBridge3 : q11EdgeS001G020082P08LogY = N3.frac (-45641560207) (229236346737) := rfl
  have hInt4 : (229236346737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229236346737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52549302665326090547169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45641560207 : Int) * (-45641560207 : Int) * (52549302665326090547169 : Int) = (2083152018129205882849 : Int) * 229236346737 * 229236346737 := rfl
  have hBridge8 : (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogY) = N3.frac (2083152018129205882849) (52549302665326090547169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P08LogY ^ 2) = (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogY) := pow_two q11EdgeS001G020082P08LogY
  have hBridge10 : (q11EdgeS001G020082P08LogY ^ 2) = N3.frac (2083152018129205882849) (52549302665326090547169) := hBridge9.trans hBridge8
  have hInt11 : (145111179377325003805179568622425592895415345900066030511658306427809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52549302665326090547169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7625491285221477246914148665416355600111640847739491909978329088219026619987593106607822721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9039884700780687049953659799835238840456173642025872667894406049 : Int) * (2083152018129205882849 : Int) * (7625491285221477246914148665416355600111640847739491909978329088219026619987593106607822721 : Int) = (18831454058086620687154970088330297836984570822066521229645672338840712593469530953601 : Int) * 145111179377325003805179568622425592895415345900066030511658306427809 * 52549302665326090547169 := rfl
  have hBridge15 : (q11EdgeS001G020082P08LogP3 * (q11EdgeS001G020082P08LogY ^ 2)) = N3.frac (18831454058086620687154970088330297836984570822066521229645672338840712593469530953601) (7625491285221477246914148665416355600111640847739491909978329088219026619987593106607822721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7625491285221477246914148665416355600111640847739491909978329088219026619987593106607822721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7625491285221477246914148665416355600111640847739491909978329088219026619987593106607822721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18831454058086620687154970088330297836984570822066521229645672338840712593469530953601 : Int) * 7625491285221477246914148665416355600111640847739491909978329088219026619987593106607822721 = (18831454058086620687154970088330297836984570822066521229645672338840712593469530953601 : Int) * 7625491285221477246914148665416355600111640847739491909978329088219026619987593106607822721 := rfl
  have hBridge19 : (q11EdgeS001G020082P08LogP3 * (q11EdgeS001G020082P08LogY ^ 2)) = q11EdgeS001G020082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P08LogY ^ 2) 3 q11EdgeS001G020082P08LogP3 q11EdgeS001G020082P08LogP4 q11EdgeS001G020082P08LogP3_exact hBridge19
theorem q11EdgeS001G020082P08LogP5_exact : (q11EdgeS001G020082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G020082P08LogP5 := by
  have hBridge1 : q11EdgeS001G020082P08LogP5 = N3.frac (39228781525410567750152888171833743133996347387194499186832694323705380385636159971330890695659950060689249) (400714249518909850032132848048566607126607753202482023772295930781489997888729659966230418490617928925586640426849) := rfl
  have hBridge2 : q11EdgeS001G020082P08LogP4 = N3.frac (18831454058086620687154970088330297836984570822066521229645672338840712593469530953601) (7625491285221477246914148665416355600111640847739491909978329088219026619987593106607822721) := rfl
  have hBridge3 : q11EdgeS001G020082P08LogY = N3.frac (-45641560207) (229236346737) := rfl
  have hInt4 : (229236346737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229236346737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52549302665326090547169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45641560207 : Int) * (-45641560207 : Int) * (52549302665326090547169 : Int) = (2083152018129205882849 : Int) * 229236346737 * 229236346737 := rfl
  have hBridge8 : (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogY) = N3.frac (2083152018129205882849) (52549302665326090547169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P08LogY ^ 2) = (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogY) := pow_two q11EdgeS001G020082P08LogY
  have hBridge10 : (q11EdgeS001G020082P08LogY ^ 2) = N3.frac (2083152018129205882849) (52549302665326090547169) := hBridge9.trans hBridge8
  have hInt11 : (7625491285221477246914148665416355600111640847739491909978329088219026619987593106607822721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52549302665326090547169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (400714249518909850032132848048566607126607753202482023772295930781489997888729659966230418490617928925586640426849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18831454058086620687154970088330297836984570822066521229645672338840712593469530953601 : Int) * (2083152018129205882849 : Int) * (400714249518909850032132848048566607126607753202482023772295930781489997888729659966230418490617928925586640426849 : Int) = (39228781525410567750152888171833743133996347387194499186832694323705380385636159971330890695659950060689249 : Int) * 7625491285221477246914148665416355600111640847739491909978329088219026619987593106607822721 * 52549302665326090547169 := rfl
  have hBridge15 : (q11EdgeS001G020082P08LogP4 * (q11EdgeS001G020082P08LogY ^ 2)) = N3.frac (39228781525410567750152888171833743133996347387194499186832694323705380385636159971330890695659950060689249) (400714249518909850032132848048566607126607753202482023772295930781489997888729659966230418490617928925586640426849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (400714249518909850032132848048566607126607753202482023772295930781489997888729659966230418490617928925586640426849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (400714249518909850032132848048566607126607753202482023772295930781489997888729659966230418490617928925586640426849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39228781525410567750152888171833743133996347387194499186832694323705380385636159971330890695659950060689249 : Int) * 400714249518909850032132848048566607126607753202482023772295930781489997888729659966230418490617928925586640426849 = (39228781525410567750152888171833743133996347387194499186832694323705380385636159971330890695659950060689249 : Int) * 400714249518909850032132848048566607126607753202482023772295930781489997888729659966230418490617928925586640426849 := rfl
  have hBridge19 : (q11EdgeS001G020082P08LogP4 * (q11EdgeS001G020082P08LogY ^ 2)) = q11EdgeS001G020082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P08LogY ^ 2) 4 q11EdgeS001G020082P08LogP4 q11EdgeS001G020082P08LogP5 q11EdgeS001G020082P08LogP4_exact hBridge19
theorem q11EdgeS001G020082P08LogP6_exact : (q11EdgeS001G020082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G020082P08LogP6 := by
  have hBridge1 : q11EdgeS001G020082P08LogP6 = N3.frac (81719515403408731837337922137036624341047083861139538509253645913515139253947289519746255225995451072542295145537087546487790401) (21057254380278193479072345515601943189960512216576908273532738983765202324256994117116612449989801401214048086007278993113692646128540481) := rfl
  have hBridge2 : q11EdgeS001G020082P08LogP5 = N3.frac (39228781525410567750152888171833743133996347387194499186832694323705380385636159971330890695659950060689249) (400714249518909850032132848048566607126607753202482023772295930781489997888729659966230418490617928925586640426849) := rfl
  have hBridge3 : q11EdgeS001G020082P08LogY = N3.frac (-45641560207) (229236346737) := rfl
  have hInt4 : (229236346737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229236346737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52549302665326090547169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45641560207 : Int) * (-45641560207 : Int) * (52549302665326090547169 : Int) = (2083152018129205882849 : Int) * 229236346737 * 229236346737 := rfl
  have hBridge8 : (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogY) = N3.frac (2083152018129205882849) (52549302665326090547169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P08LogY ^ 2) = (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogY) := pow_two q11EdgeS001G020082P08LogY
  have hBridge10 : (q11EdgeS001G020082P08LogY ^ 2) = N3.frac (2083152018129205882849) (52549302665326090547169) := hBridge9.trans hBridge8
  have hInt11 : (400714249518909850032132848048566607126607753202482023772295930781489997888729659966230418490617928925586640426849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52549302665326090547169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21057254380278193479072345515601943189960512216576908273532738983765202324256994117116612449989801401214048086007278993113692646128540481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39228781525410567750152888171833743133996347387194499186832694323705380385636159971330890695659950060689249 : Int) * (2083152018129205882849 : Int) * (21057254380278193479072345515601943189960512216576908273532738983765202324256994117116612449989801401214048086007278993113692646128540481 : Int) = (81719515403408731837337922137036624341047083861139538509253645913515139253947289519746255225995451072542295145537087546487790401 : Int) * 400714249518909850032132848048566607126607753202482023772295930781489997888729659966230418490617928925586640426849 * 52549302665326090547169 := rfl
  have hBridge15 : (q11EdgeS001G020082P08LogP5 * (q11EdgeS001G020082P08LogY ^ 2)) = N3.frac (81719515403408731837337922137036624341047083861139538509253645913515139253947289519746255225995451072542295145537087546487790401) (21057254380278193479072345515601943189960512216576908273532738983765202324256994117116612449989801401214048086007278993113692646128540481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21057254380278193479072345515601943189960512216576908273532738983765202324256994117116612449989801401214048086007278993113692646128540481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21057254380278193479072345515601943189960512216576908273532738983765202324256994117116612449989801401214048086007278993113692646128540481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81719515403408731837337922137036624341047083861139538509253645913515139253947289519746255225995451072542295145537087546487790401 : Int) * 21057254380278193479072345515601943189960512216576908273532738983765202324256994117116612449989801401214048086007278993113692646128540481 = (81719515403408731837337922137036624341047083861139538509253645913515139253947289519746255225995451072542295145537087546487790401 : Int) * 21057254380278193479072345515601943189960512216576908273532738983765202324256994117116612449989801401214048086007278993113692646128540481 := rfl
  have hBridge19 : (q11EdgeS001G020082P08LogP5 * (q11EdgeS001G020082P08LogY ^ 2)) = q11EdgeS001G020082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P08LogY ^ 2) 5 q11EdgeS001G020082P08LogP5 q11EdgeS001G020082P08LogP6 q11EdgeS001G020082P08LogP5_exact hBridge19
def q11EdgeS001G020082P08LogPositive : QI := ⟨((159182475805 : Rat) / 549755813888), ((318364955151 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G020082P08LogPositive_exact : logPos q11EdgeS001G020082P08LogArgument q11EdgeS001G020082P08LogK = q11EdgeS001G020082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G020082P08LogArgument q11EdgeS001G020082P08LogK q11EdgeS001G020082P08LogDown q11EdgeS001G020082P08LogUp q11EdgeS001G020082P08LogY q11EdgeS001G020082P08LogH0 q11EdgeS001G020082P08LogP6 q11EdgeS001G020082P08LogPositive
    q11EdgeS001G020082P08LogDown_exact q11EdgeS001G020082P08LogUp_exact q11EdgeS001G020082P08LogY_exact q11EdgeS001G020082P08LogH0_exact q11EdgeS001G020082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P08LogDown = N3.frac (91797393265) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G020082P08LogUp = N3.frac (734379146121) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G020082P08LogY = N3.frac (-45641560207) (229236346737) := rfl
  have hBridge7 : q11EdgeS001G020082P08LogH0 = N3.frac (156363473038431438839304857601416282556054603533059182324144555631724617248311279096550456555350257205472043653466508) (154274986064780292262371146498698143743743984982955579152333933350873649187160919086998711118887902636350856564336865) := rfl
  have hBridge8 : q11EdgeS001G020082P08LogP6 = N3.frac (81719515403408731837337922137036624341047083861139538509253645913515139253947289519746255225995451072542295145537087546487790401) (21057254380278193479072345515601943189960512216576908273532738983765202324256994117116612449989801401214048086007278993113692646128540481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (91797393265 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91797393264 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G020082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (229236346737 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229236346736 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-45641560207 : Int) * 1 < (0 : Int) * 229236346737 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45641560206 rfl
  have hBridge16 : q11EdgeS001G020082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G020082P08LogY) = N3.frac (45641560207) (229236346737) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-45641560207) (229236346737))
  have hInt18 : (229236346737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (154274986064780292262371146498698143743743984982955579152333933350873649187160919086998711118887902636350856564336865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35365434198391818220781110316559791198339163416110926177633070088431920126944518656442838010721484478581221375769278133611559505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-45641560207 : Int) * (156363473038431438839304857601416282556054603533059182324144555631724617248311279096550456555350257205472043653466508 : Int) * (35365434198391818220781110316559791198339163416110926177633070088431920126944518656442838010721484478581221375769278133611559505 : Int) = (-7136672868859189740625770856242602868752290039533635584941633925636620037382829913962388228884356592216487850265023869140047156 : Int) * 229236346737 * 154274986064780292262371146498698143743743984982955579152333933350873649187160919086998711118887902636350856564336865 := rfl
  have hBridge22 : (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogH0) = N3.frac (-7136672868859189740625770856242602868752290039533635584941633925636620037382829913962388228884356592216487850265023869140047156) (35365434198391818220781110316559791198339163416110926177633070088431920126944518656442838010721484478581221375769278133611559505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (35365434198391818220781110316559791198339163416110926177633070088431920126944518656442838010721484478581221375769278133611559505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35365434198391818220781110316559791198339163416110926177633070088431920126944518656442838010721484478581221375769278133611559505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7136672868859189740625770856242602868752290039533635584941633925636620037382829913962388228884356592216487850265023869140047156 : Int) * (35365434198391818220781110316559791198339163416110926177633070088431920126944518656442838010721484478581221375769278133611559505 : Int) = (-14273345737718379481251541712485205737504580079067271169883267851273240074765659827924776457768713184432975700530047738280094312 : Int) * 1 * 35365434198391818220781110316559791198339163416110926177633070088431920126944518656442838010721484478581221375769278133611559505 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogH0)) = N3.frac (-14273345737718379481251541712485205737504580079067271169883267851273240074765659827924776457768713184432975700530047738280094312) (35365434198391818220781110316559791198339163416110926177633070088431920126944518656442838010721484478581221375769278133611559505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (229236346737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (21057254380278193479072345515601943189960512216576908273532738983765202324256994117116612449989801401214048086007278993113692646128540481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4827088066446664014888600549722394092364763835817348584218994993603716933798334609328712958248713186122471979799355805171306682690369146374256760497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45641560207 : Int) * (81719515403408731837337922137036624341047083861139538509253645913515139253947289519746255225995451072542295145537087546487790401 : Int) * (4827088066446664014888600549722394092364763835817348584218994993603716933798334609328712958248713186122471979799355805171306682690369146374256760497 : Int) = (3729806182371543527183376503821835194425942179469978274498295306595960743265024277019958823260059771635561888438994808604452396977638173007 : Int) * 229236346737 * 21057254380278193479072345515601943189960512216576908273532738983765202324256994117116612449989801401214048086007278993113692646128540481 := rfl
  have hBridge32 : ((-q11EdgeS001G020082P08LogY) * q11EdgeS001G020082P08LogP6) = N3.frac (3729806182371543527183376503821835194425942179469978274498295306595960743265024277019958823260059771635561888438994808604452396977638173007) (4827088066446664014888600549722394092364763835817348584218994993603716933798334609328712958248713186122471979799355805171306682690369146374256760497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (229236346737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (229236346737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (52549302665326090547169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-45641560207 : Int) * (-45641560207 : Int) * (52549302665326090547169 : Int) = (2083152018129205882849 : Int) * 229236346737 * 229236346737 := rfl
  have hBridge37 : (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogY) = N3.frac (2083152018129205882849) (52549302665326090547169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G020082P08LogY ^ 2) = (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogY) := pow_two q11EdgeS001G020082P08LogY
  have hBridge39 : (q11EdgeS001G020082P08LogY ^ 2) = N3.frac (2083152018129205882849) (52549302665326090547169) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (52549302665326090547169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (52549302665326090547169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 52549302665326090547169 - (2083152018129205882849 : Int) * 1) * (52549302665326090547169 : Int) = (50466150647196884664320 : Int) * 1 * 52549302665326090547169 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G020082P08LogY ^ 2)) = N3.frac (50466150647196884664320) (52549302665326090547169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4827088066446664014888600549722394092364763835817348584218994993603716933798334609328712958248713186122471979799355805171306682690369146374256760497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (52549302665326090547169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4635733324570311935332105040679649947924991274245972582009914340655279170977520502951461879314872629668990126772484518975864672901401500616658780160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (50466150647196884664320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3729806182371543527183376503821835194425942179469978274498295306595960743265024277019958823260059771635561888438994808604452396977638173007 : Int) * 52549302665326090547169 * (4635733324570311935332105040679649947924991274245972582009914340655279170977520502951461879314872629668990126772484518975864672901401500616658780160 : Int) = (3729806182371543527183376503821835194425942179469978274498295306595960743265024277019958823260059771635561888438994808604452396977638173007 : Int) * 4827088066446664014888600549722394092364763835817348584218994993603716933798334609328712958248713186122471979799355805171306682690369146374256760497 * (50466150647196884664320 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G020082P08LogY) * q11EdgeS001G020082P08LogP6) / ((1 : Rat) - (q11EdgeS001G020082P08LogY ^ 2))) = N3.frac (3729806182371543527183376503821835194425942179469978274498295306595960743265024277019958823260059771635561888438994808604452396977638173007) (4635733324570311935332105040679649947924991274245972582009914340655279170977520502951461879314872629668990126772484518975864672901401500616658780160) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4635733324570311935332105040679649947924991274245972582009914340655279170977520502951461879314872629668990126772484518975864672901401500616658780160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2317866662285155967666052520339824973962495637122986291004957170327639585488760251475730939657436314834495063386242259487932336450700750308329390080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3729806182371543527183376503821835194425942179469978274498295306595960743265024277019958823260059771635561888438994808604452396977638173007 : Int) * (2317866662285155967666052520339824973962495637122986291004957170327639585488760251475730939657436314834495063386242259487932336450700750308329390080 : Int) = (3729806182371543527183376503821835194425942179469978274498295306595960743265024277019958823260059771635561888438994808604452396977638173007 : Int) * 1 * 4635733324570311935332105040679649947924991274245972582009914340655279170977520502951461879314872629668990126772484518975864672901401500616658780160 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G020082P08LogY) * q11EdgeS001G020082P08LogP6) / ((1 : Rat) - (q11EdgeS001G020082P08LogY ^ 2)))) = N3.frac (3729806182371543527183376503821835194425942179469978274498295306595960743265024277019958823260059771635561888438994808604452396977638173007) (2317866662285155967666052520339824973962495637122986291004957170327639585488760251475730939657436314834495063386242259487932336450700750308329390080) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G020082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G020082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G020082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G020082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((734379146121 : Int) * 137438953472 - (91797393265 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS001G020082P08LogUp - q11EdgeS001G020082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734379146120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (91797393265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (734379146120 : Int) = (1 : Int) * 1099511627776 * (91797393265 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G020082P08LogUp - q11EdgeS001G020082P08LogDown) / q11EdgeS001G020082P08LogDown) = N3.frac (1) (734379146120) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (35365434198391818220781110316559791198339163416110926177633070088431920126944518656442838010721484478581221375769278133611559505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2317866662285155967666052520339824973962495637122986291004957170327639585488760251475730939657436314834495063386242259487932336450700750308329390080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (178475732995957009510286044066166522995112164058469944407381702115228248082634539363631282353622596242256119880740653980570789906703957773741363036160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14273345737718379481251541712485205737504580079067271169883267851273240074765659827924776457768713184432975700530047738280094312 : Int) * 2317866662285155967666052520339824973962495637122986291004957170327639585488760251475730939657436314834495063386242259487932336450700750308329390080 - (3729806182371543527183376503821835194425942179469978274498295306595960743265024277019958823260059771635561888438994808604452396977638173007 : Int) * 35365434198391818220781110316559791198339163416110926177633070088431920126944518656442838010721484478581221375769278133611559505) * (178475732995957009510286044066166522995112164058469944407381702115228248082634539363631282353622596242256119880740653980570789906703957773741363036160 : Int) = (-72032081911117205227193651800134324697405310351525428358174191489367559133629368396919556804480748553427450288833784567850844615121301711953745456323 : Int) * 35365434198391818220781110316559791198339163416110926177633070088431920126944518656442838010721484478581221375769278133611559505 * 2317866662285155967666052520339824973962495637122986291004957170327639585488760251475730939657436314834495063386242259487932336450700750308329390080 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082P08LogY) * q11EdgeS001G020082P08LogP6) / ((1 : Rat) - (q11EdgeS001G020082P08LogY ^ 2))))) = N3.frac (-72032081911117205227193651800134324697405310351525428358174191489367559133629368396919556804480748553427450288833784567850844615121301711953745456323) (178475732995957009510286044066166522995112164058469944407381702115228248082634539363631282353622596242256119880740653980570789906703957773741363036160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G020082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (178475732995957009510286044066166522995112164058469944407381702115228248082634539363631282353622596242256119880740653980570789906703957773741363036160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17020772266002369833973507315270092296134201436850542488802118503115486915839628158915642009126910804963695514749589345986441603346248414396416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-72032081911117205227193651800134324697405310351525428358174191489367559133629368396919556804480748553427450288833784567850844615121301711953745456323 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 178475732995957009510286044066166522995112164058469944407381702115228248082634539363631282353622596242256119880740653980570789906703957773741363036160) * (17020772266002369833973507315270092296134201436850542488802118503115486915839628158915642009126910804963695514749589345986441603346248414396416000000000000000000000 : Int) = (4928385659542083440012104486270128699862322853931951046457254983538539120762326650027284168931608342206065436168336924259256728302445733483849199274411395245927597 : Int) * 178475732995957009510286044066166522995112164058469944407381702115228248082634539363631282353622596242256119880740653980570789906703957773741363036160 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082P08LogY) * q11EdgeS001G020082P08LogP6) / ((1 : Rat) - (q11EdgeS001G020082P08LogY ^ 2))))) + ((q11EdgeS001G020082P08LogK : Rat) * L2.lo)) = N3.frac (4928385659542083440012104486270128699862322853931951046457254983538539120762326650027284168931608342206065436168336924259256728302445733483849199274411395245927597) (17020772266002369833973507315270092296134201436850542488802118503115486915839628158915642009126910804963695514749589345986441603346248414396416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (35365434198391818220781110316559791198339163416110926177633070088431920126944518656442838010721484478581221375769278133611559505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2317866662285155967666052520339824973962495637122986291004957170327639585488760251475730939657436314834495063386242259487932336450700750308329390080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (11898382199730467300685736271077768199674144270564662960492113474348549872175635957575418823574839749483741325382710265371385993780263851582757535744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14273345737718379481251541712485205737504580079067271169883267851273240074765659827924776457768713184432975700530047738280094312 : Int) * 2317866662285155967666052520339824973962495637122986291004957170327639585488760251475730939657436314834495063386242259487932336450700750308329390080 + (3729806182371543527183376503821835194425942179469978274498295306595960743265024277019958823260059771635561888438994808604452396977638173007 : Int) * 35365434198391818220781110316559791198339163416110926177633070088431920126944518656442838010721484478581221375769278133611559505) * (11898382199730467300685736271077768199674144270564662960492113474348549872175635957575418823574839749483741325382710265371385993780263851582757535744 : Int) = (-4802138755781803542798396574259622873922846027328688847986502481108672127856760928940387876227139318091883030463816916549709606002375505159831120883 : Int) * 35365434198391818220781110316559791198339163416110926177633070088431920126944518656442838010721484478581221375769278133611559505 * 2317866662285155967666052520339824973962495637122986291004957170327639585488760251475730939657436314834495063386242259487932336450700750308329390080 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082P08LogY) * q11EdgeS001G020082P08LogP6) / ((1 : Rat) - (q11EdgeS001G020082P08LogY ^ 2))))) = N3.frac (-4802138755781803542798396574259622873922846027328688847986502481108672127856760928940387876227139318091883030463816916549709606002375505159831120883) (11898382199730467300685736271077768199674144270564662960492113474348549872175635957575418823574839749483741325382710265371385993780263851582757535744) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (11898382199730467300685736271077768199674144270564662960492113474348549872175635957575418823574839749483741325382710265371385993780263851582757535744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734379146120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (59491910998652336503428681355388840998370721352823314802460567371742749360878179787877094117874198747418706626913551326856929968901319257913787678720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4802138755781803542798396574259622873922846027328688847986502481108672127856760928940387876227139318091883030463816916549709606002375505159831120883 : Int) * 734379146120 + (1 : Int) * 11898382199730467300685736271077768199674144270564662960492113474348549872175635957575418823574839749483741325382710265371385993780263851582757535744) * (59491910998652336503428681355388840998370721352823314802460567371742749360878179787877094117874198747418706626913551326856929968901319257913787678720 : Int) = (-24010693778828007909570152025936924088875994131083201383192141169574718333834262818105826913916558537686362099945709671661259935918336423697004698559 : Int) * 11898382199730467300685736271077768199674144270564662960492113474348549872175635957575418823574839749483741325382710265371385993780263851582757535744 * 734379146120 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082P08LogY) * q11EdgeS001G020082P08LogP6) / ((1 : Rat) - (q11EdgeS001G020082P08LogY ^ 2))))) + ((q11EdgeS001G020082P08LogUp - q11EdgeS001G020082P08LogDown) / q11EdgeS001G020082P08LogDown)) = N3.frac (-24010693778828007909570152025936924088875994131083201383192141169574718333834262818105826913916558537686362099945709671661259935918336423697004698559) (59491910998652336503428681355388840998370721352823314802460567371742749360878179787877094117874198747418706626913551326856929968901319257913787678720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G020082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (59491910998652336503428681355388840998370721352823314802460567371742749360878179787877094117874198747418706626913551326856929968901319257913787678720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5673590755334123277991169105090030765378067145616847496267372834371828971946542719638547336375636934987898504916529781995480534448749471465472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-24010693778828007909570152025936924088875994131083201383192141169574718333834262818105826913916558537686362099945709671661259935918336423697004698559 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 59491910998652336503428681355388840998370721352823314802460567371742749360878179787877094117874198747418706626913551326856929968901319257913787678720) * (5673590755334123277991169105090030765378067145616847496267372834371828971946542719638547336375636934987898504916529781995480534448749471465472000000000000000000000 : Int) = (1642795238114458031673526642903371625142287079213062468735138771085451318342168678872025793648720072749540582634823441061339847520563967042888283104462814000055921 : Int) * 59491910998652336503428681355388840998370721352823314802460567371742749360878179787877094117874198747418706626913551326856929968901319257913787678720 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082P08LogY) * q11EdgeS001G020082P08LogP6) / ((1 : Rat) - (q11EdgeS001G020082P08LogY ^ 2))))) + ((q11EdgeS001G020082P08LogUp - q11EdgeS001G020082P08LogDown) / q11EdgeS001G020082P08LogDown)) + ((q11EdgeS001G020082P08LogK : Rat) * L2.hi)) = N3.frac (1642795238114458031673526642903371625142287079213062468735138771085451318342168678872025793648720072749540582634823441061339847520563967042888283104462814000055921) (5673590755334123277991169105090030765378067145616847496267372834371828971946542719638547336375636934987898504916529781995480534448749471465472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17020772266002369833973507315270092296134201436850542488802118503115486915839628158915642009126910804963695514749589345986441603346248414396416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (318364951610 : Int) * 17020772266002369833973507315270092296134201436850542488802118503115486915839628158915642009126910804963695514749589345986441603346248414396416000000000000000000000 ≤ (4928385659542083440012104486270128699862322853931951046457254983538539120762326650027284168931608342206065436168336924259256728302445733483849199274411395245927597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 336989563823262394317501691638317710249946776027600845299606895570251654952533086735918385638780181792502540755559606283087140379093302892511291133160012510134272 rfl
  have hInt115 : (4928385659542083440012104486270128699862322853931951046457254983538539120762326650027284168931608342206065436168336924259256728302445733483849199274411395245927597 : Int) * 1099511627776 < ((318364951610 : Int)+1) * 17020772266002369833973507315270092296134201436850542488802118503115486915839628158915642009126910804963695514749589345986441603346248414396416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16683782702179107439656005623631774585884254660822941643502511607545235260887095072179723623488130623171192973994029739703354462967155111503904708866839987489865727 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082P08LogY) * q11EdgeS001G020082P08LogP6) / ((1 : Rat) - (q11EdgeS001G020082P08LogY ^ 2))))) + ((q11EdgeS001G020082P08LogK : Rat) * L2.lo))) = N3.frac (318364951610) 1099511627776 := root129_rdn_cert (318364951610 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5673590755334123277991169105090030765378067145616847496267372834371828971946542719638547336375636934987898504916529781995480534448749471465472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((318364955151 : Int)-1) * 5673590755334123277991169105090030765378067145616847496267372834371828971946542719638547336375636934987898504916529781995480534448749471465472000000000000000000000 < (1642795238114458031673526642903371625142287079213062468735138771085451318342168678872025793648720072749540582634823441061339847520563967042888283104462814000055921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 486486743166710307137532907138034469050795887393593182297112344771368713259353008980873167706732658483102125084934958392769580166915307125027271263007453736861695 rfl
  have hInt119 : (1642795238114458031673526642903371625142287079213062468735138771085451318342168678872025793648720072749540582634823441061339847520563967042888283104462814000055921 : Int) * 1099511627776 ≤ (318364955151 : Int) * 5673590755334123277991169105090030765378067145616847496267372834371828971946542719638547336375636934987898504916529781995480534448749471465472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5187104012167412970853636197951996296327271258223254313970260489600460258687189710657674168668904276504796379831594823602710954281834164340444728736992546263138304 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082P08LogY) * q11EdgeS001G020082P08LogP6) / ((1 : Rat) - (q11EdgeS001G020082P08LogY ^ 2))))) + ((q11EdgeS001G020082P08LogUp - q11EdgeS001G020082P08LogDown) / q11EdgeS001G020082P08LogDown)) + ((q11EdgeS001G020082P08LogK : Rat) * L2.hi))) = N3.frac (318364955151) 1099511627776 := root129_rup_cert (318364955151 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G020082P08LogPositive.lo = N3.frac (159182475805) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G020082P08LogPositive.hi = N3.frac (318364955151) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (318364951610 : Int) * 549755813888 = (159182475805 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082P08LogY) * q11EdgeS001G020082P08LogP6) / ((1 : Rat) - (q11EdgeS001G020082P08LogY ^ 2))))) + ((q11EdgeS001G020082P08LogK : Rat) * L2.lo))) = q11EdgeS001G020082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (318364955151 : Int) * 1099511627776 = (318364955151 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G020082P08LogY * q11EdgeS001G020082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082P08LogY) * q11EdgeS001G020082P08LogP6) / ((1 : Rat) - (q11EdgeS001G020082P08LogY ^ 2))))) + ((q11EdgeS001G020082P08LogUp - q11EdgeS001G020082P08LogDown) / q11EdgeS001G020082P08LogDown)) + ((q11EdgeS001G020082P08LogK : Rat) * L2.hi))) = q11EdgeS001G020082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G020082P08LogValue : QI := ⟨((159182475805 : Rat) / 549755813888), ((318364955151 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G020082P08LogValue_exact : logI q11EdgeS001G020082P08LogArgument = q11EdgeS001G020082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G020082P08LogArgument q11EdgeS001G020082P08LogK q11EdgeS001G020082P08LogPositive q11EdgeS001G020082P08LogValue q11EdgeS001G020082P08LogK_exact q11EdgeS001G020082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P08LogArgument = N3.frac (33539876398552947055695248670630162398374081) (25107932523135541619802086076706002025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25107932523135541619802086076706002025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25107932523135541619802086076706002024999999 rfl
  have hInt7 : (0 : Int) * 25107932523135541619802086076706002025000000 < (33539876398552947055695248670630162398374081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33539876398552947055695248670630162398374080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G020082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G020082P08LogPositive.lo = N3.frac (159182475805) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G020082P08LogPositive.hi = N3.frac (318364955151) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G020082P08LogValue.lo = N3.frac (159182475805) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G020082P08LogValue.hi = N3.frac (318364955151) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (159182475805 : Int) * 549755813888 = (159182475805 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G020082P08LogPositive.lo = q11EdgeS001G020082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (318364955151 : Int) * 1099511627776 = (318364955151 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G020082P08LogPositive.hi = q11EdgeS001G020082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G020082P08AtanMagnitude : Rat := ((5766903564525647256991 : Rat) / 531695096850000000000)
def q11EdgeS001G020082P08AtanReduced : Rat := ((531695096850000000000 : Rat) / 5766903564525647256991)
def q11EdgeS001G020082P08AtanRatio : Rat := ((531695096850000000000 : Rat) / 5766903564525647256991)
def q11EdgeS001G020082P08AtanDown : Rat := ((101372415001 : Rat) / 1099511627776)
def q11EdgeS001G020082P08AtanUp : Rat := ((50686207501 : Rat) / 549755813888)
def q11EdgeS001G020082P08AtanIndex : Nat := 0
theorem q11EdgeS001G020082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G020082P08AtanArgument = q11EdgeS001G020082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G020082P08AtanArgument = N3.frac (5766903564525647256991) (531695096850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (531695096850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531695096849999999999 rfl
  have hInt5 : (0 : Int) * 531695096850000000000 ≤ (5766903564525647256991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5766903564525647256991 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G020082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G020082P08AtanMagnitude = N3.frac (5766903564525647256991) (531695096850000000000) := rfl
  have hInt8 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5766903564525647256991 : Int) * 531695096850000000000 = (5766903564525647256991 : Int) * 531695096850000000000 := rfl
  have hBridge11 : q11EdgeS001G020082P08AtanArgument = q11EdgeS001G020082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G020082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G020082P08AtanMagnitude = q11EdgeS001G020082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G020082P08AtanMagnitude = N3.frac (5766903564525647256991) (531695096850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (531695096850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531695096849999999999 rfl
  have hInt5 : (1 : Int) * 531695096850000000000 < (5766903564525647256991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5235208467675647256990 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G020082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5766903564525647256991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5766903564525647256991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 531695096850000000000 * (5766903564525647256991 : Int) = (531695096850000000000 : Int) * 1 * (5766903564525647256991 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G020082P08AtanMagnitude) = N3.frac (531695096850000000000) (5766903564525647256991) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G020082P08AtanReduced = N3.frac (531695096850000000000) (5766903564525647256991) := rfl
  have hInt14 : (5766903564525647256991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5766903564525647256991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (531695096850000000000 : Int) * 5766903564525647256991 = (531695096850000000000 : Int) * 5766903564525647256991 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G020082P08AtanMagnitude) = q11EdgeS001G020082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G020082P08AtanIndex_exact : atIdx q11EdgeS001G020082P08AtanReduced = q11EdgeS001G020082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G020082P08AtanReduced = N3.frac (531695096850000000000) (5766903564525647256991) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5766903564525647256991 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5766903564525647256990 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (531695096850000000000 : Int) * 8 < (1 : Int) * 5766903564525647256991 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1513342789725647256990 rfl
  have hBridge13 : q11EdgeS001G020082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G020082P08AtanIndex]
theorem q11EdgeS001G020082P08AtanRatio_exact : (q11EdgeS001G020082P08AtanReduced - (q11EdgeS001G020082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G020082P08AtanReduced * ((q11EdgeS001G020082P08AtanIndex : Rat) / 4)) = q11EdgeS001G020082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G020082P08AtanReduced = N3.frac (531695096850000000000) (5766903564525647256991) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G020082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G020082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G020082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G020082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5766903564525647256991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5766903564525647256991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((531695096850000000000 : Int) * 1 - (0 : Int) * 5766903564525647256991) * (5766903564525647256991 : Int) = (531695096850000000000 : Int) * 5766903564525647256991 * 1 := rfl
  have hBridge16 : (q11EdgeS001G020082P08AtanReduced - ((q11EdgeS001G020082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (531695096850000000000) (5766903564525647256991) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5766903564525647256991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (531695096850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5766903564525647256991 * 1 := rfl
  have hBridge22 : (q11EdgeS001G020082P08AtanReduced * ((q11EdgeS001G020082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G020082P08AtanReduced * ((q11EdgeS001G020082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5766903564525647256991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5766903564525647256991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (531695096850000000000 : Int) * 1 * (5766903564525647256991 : Int) = (531695096850000000000 : Int) * 5766903564525647256991 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G020082P08AtanReduced - ((q11EdgeS001G020082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G020082P08AtanReduced * ((q11EdgeS001G020082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (531695096850000000000) (5766903564525647256991) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G020082P08AtanRatio = N3.frac (531695096850000000000) (5766903564525647256991) := rfl
  have hInt35 : (5766903564525647256991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5766903564525647256991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (531695096850000000000 : Int) * 5766903564525647256991 = (531695096850000000000 : Int) * 5766903564525647256991 := rfl
  have hBridge38 : ((q11EdgeS001G020082P08AtanReduced - ((q11EdgeS001G020082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G020082P08AtanReduced * ((q11EdgeS001G020082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G020082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G020082P08AtanDown_exact : rdn q11EdgeS001G020082P08AtanRatio = q11EdgeS001G020082P08AtanDown := by
  have hBridge1 : q11EdgeS001G020082P08AtanRatio = N3.frac (531695096850000000000) (5766903564525647256991) := rfl
  have hInt2 : 0 < (5766903564525647256991 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (101372415001 : Int) * 5766903564525647256991 ≤ (531695096850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4221374661771049478009 rfl
  have hInt4 : (531695096850000000000 : Int) * 1099511627776 < ((101372415001 : Int)+1) * 5766903564525647256991 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1545528902754597778981 rfl
  have hBridge5 : (rdn q11EdgeS001G020082P08AtanRatio) = N3.frac (101372415001) 1099511627776 := root129_rdn_cert (101372415001 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G020082P08AtanDown = N3.frac (101372415001) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (101372415001 : Int) * 1099511627776 = (101372415001 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G020082P08AtanRatio) = q11EdgeS001G020082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G020082P08AtanUp_exact : rup q11EdgeS001G020082P08AtanRatio = q11EdgeS001G020082P08AtanUp := by
  have hBridge1 : q11EdgeS001G020082P08AtanRatio = N3.frac (531695096850000000000) (5766903564525647256991) := rfl
  have hInt2 : 0 < (5766903564525647256991 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((101372415002 : Int)-1) * 5766903564525647256991 < (531695096850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4221374661771049478008 rfl
  have hInt4 : (531695096850000000000 : Int) * 1099511627776 ≤ (101372415002 : Int) * 5766903564525647256991 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1545528902754597778982 rfl
  have hBridge5 : (rup q11EdgeS001G020082P08AtanRatio) = N3.frac (101372415002) 1099511627776 := root129_rup_cert (101372415002 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G020082P08AtanUp = N3.frac (50686207501) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (101372415002 : Int) * 549755813888 = (50686207501 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G020082P08AtanRatio) = q11EdgeS001G020082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G020082P08AtanH0 : Rat := ((811115626091192494345367246599807341699797361709165762247646077697778106717539614399856017973187660280544547584751656367423 : Rat) / (315 * 2 ^ 400))
def q11EdgeS001G020082P08AtanH1 : Rat := ((223141662086627192213988718789960651335436048119575352846697337620045676789693562933275728436936017 : Rat) / (315 * 2 ^ 320))
def q11EdgeS001G020082P08AtanH2 : Rat := ((110639950658505077355040433832423703225000591167324870677839374039040114463 : Rat) / (315 * 2 ^ 240))
def q11EdgeS001G020082P08AtanH3 : Rat := ((13067156003468621115965331798011515386506197436285 : Rat) / (63 * 2 ^ 160))
def q11EdgeS001G020082P08AtanH4 : Rat := ((1200517883368427835754357 : Rat) / (9 * 2 ^ 80))
def q11EdgeS001G020082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G020082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G020082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G020082P08AtanP1 : Rat := ((10276366523134969830001 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G020082P08AtanP2 : Rat := ((105603708917809108414292771768056498839660001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G020082P08AtanP3 : Rat := ((1085222419041863394853227637562181799532648056829098687091609490001 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G020082P08AtanP4 : Rat := ((11152143337197355011820193280847987248145124056289129049771054434142186462501913279320001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G020082P08AtanP5 : Rat := ((114603512451577602577983615352428010041464461985736736572348463904181423070225144604159533277173587963849150001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G020082P08AtanP6 : Rat := ((1177707698791073750262096237414409637067093821262318282598649336177314247367842405507869661572870194055398760873529756032243318980001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G020082P08AtanH6_exact : hsum (-q11EdgeS001G020082P08AtanDown ^ 2) 6 0 = q11EdgeS001G020082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G020082P08AtanDown = N3.frac (101372415001) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101372415001 : Int) * (101372415001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10276366523134969830001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanDown) = N3.frac (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P08AtanDown ^ 2) = (q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanDown) := pow_two q11EdgeS001G020082P08AtanDown
  have hBridge8 : (q11EdgeS001G020082P08AtanDown ^ 2) = N3.frac (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P08AtanDown ^ 2)) = N3.frac (-10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G020082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G020082P08AtanH5_exact : hsum (-q11EdgeS001G020082P08AtanDown ^ 2) 5 1 = q11EdgeS001G020082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G020082P08AtanDown = N3.frac (101372415001) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101372415001 : Int) * (101372415001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10276366523134969830001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanDown) = N3.frac (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P08AtanDown ^ 2) = (q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanDown) := pow_two q11EdgeS001G020082P08AtanDown
  have hBridge8 : (q11EdgeS001G020082P08AtanDown ^ 2) = N3.frac (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P08AtanDown ^ 2)) = N3.frac (-10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10276366523134969830001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P08AtanDown ^ 2)) * q11EdgeS001G020082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G020082P08AtanDown ^ 2)) * q11EdgeS001G020082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G020082P08AtanDown ^ 2)) * q11EdgeS001G020082P08AtanH6)) = q11EdgeS001G020082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P08AtanDown ^ 2) 5 0 q11EdgeS001G020082P08AtanH6 q11EdgeS001G020082P08AtanH5 q11EdgeS001G020082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1517db135ebdea17 : q11EdgeS001G020082P08AtanH4 = N3.frac (1200517883368427835754357) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G020082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P08AtanH4_exact : hsum (-q11EdgeS001G020082P08AtanDown ^ 2) 4 2 = q11EdgeS001G020082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G020082P08AtanDown = N3.frac (101372415001) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101372415001 : Int) * (101372415001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10276366523134969830001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanDown) = N3.frac (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P08AtanDown ^ 2) = (q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanDown) := pow_two q11EdgeS001G020082P08AtanDown
  have hBridge8 : (q11EdgeS001G020082P08AtanDown ^ 2) = N3.frac (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P08AtanDown ^ 2)) = N3.frac (-10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P08AtanH4 = N3.frac (1200517883368427835754357) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1517db135ebdea17
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-10276366523134969830001 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-934215138466815439091 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P08AtanDown ^ 2)) * q11EdgeS001G020082P08AtanH5) = N3.frac (-934215138466815439091) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-934215138466815439091 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1200517883368427835754357 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G020082P08AtanDown ^ 2)) * q11EdgeS001G020082P08AtanH5)) = N3.frac (1200517883368427835754357) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1200517883368427835754357 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1200517883368427835754357 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G020082P08AtanDown ^ 2)) * q11EdgeS001G020082P08AtanH5)) = q11EdgeS001G020082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P08AtanDown ^ 2) 4 1 q11EdgeS001G020082P08AtanH5 q11EdgeS001G020082P08AtanH4 q11EdgeS001G020082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e7e9a1dd7c79a973 : q11EdgeS001G020082P08AtanH3 = N3.frac (13067156003468621115965331798011515386506197436285) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G020082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P08AtanH3_exact : hsum (-q11EdgeS001G020082P08AtanDown ^ 2) 3 3 = q11EdgeS001G020082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G020082P08AtanDown = N3.frac (101372415001) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101372415001 : Int) * (101372415001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10276366523134969830001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanDown) = N3.frac (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P08AtanDown ^ 2) = (q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanDown) := pow_two q11EdgeS001G020082P08AtanDown
  have hBridge8 : (q11EdgeS001G020082P08AtanDown ^ 2) = N3.frac (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P08AtanDown ^ 2)) = N3.frac (-10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P08AtanH3 = N3.frac (13067156003468621115965331798011515386506197436285) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e7e9a1dd7c79a973
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P08AtanH4 = N3.frac (1200517883368427835754357) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1517db135ebdea17
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-10276366523134969830001 : Int) * (1200517883368427835754357 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-12336961787072163981118813776433112913885064357 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P08AtanDown ^ 2)) * q11EdgeS001G020082P08AtanH4) = N3.frac (-12336961787072163981118813776433112913885064357) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-12336961787072163981118813776433112913885064357 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13067156003468621115965331798011515386506197436285 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G020082P08AtanDown ^ 2)) * q11EdgeS001G020082P08AtanH4)) = N3.frac (13067156003468621115965331798011515386506197436285) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13067156003468621115965331798011515386506197436285 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13067156003468621115965331798011515386506197436285 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G020082P08AtanDown ^ 2)) * q11EdgeS001G020082P08AtanH4)) = q11EdgeS001G020082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P08AtanDown ^ 2) 3 2 q11EdgeS001G020082P08AtanH4 q11EdgeS001G020082P08AtanH3 q11EdgeS001G020082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_97e6de0f756ffa35 : q11EdgeS001G020082P08AtanH2 = N3.frac (110639950658505077355040433832423703225000591167324870677839374039040114463) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G020082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P08AtanH2_exact : hsum (-q11EdgeS001G020082P08AtanDown ^ 2) 2 4 = q11EdgeS001G020082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G020082P08AtanDown = N3.frac (101372415001) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101372415001 : Int) * (101372415001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10276366523134969830001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanDown) = N3.frac (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P08AtanDown ^ 2) = (q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanDown) := pow_two q11EdgeS001G020082P08AtanDown
  have hBridge8 : (q11EdgeS001G020082P08AtanDown ^ 2) = N3.frac (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P08AtanDown ^ 2)) = N3.frac (-10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P08AtanH2 = N3.frac (110639950658505077355040433832423703225000591167324870677839374039040114463) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_97e6de0f756ffa35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P08AtanH3 = N3.frac (13067156003468621115965331798011515386506197436285) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e7e9a1dd7c79a973
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-10276366523134969830001 : Int) * (13067156003468621115965331798011515386506197436285 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-134282884506627081741461742876032654426178867167824736764363328478986285 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P08AtanDown ^ 2)) * q11EdgeS001G020082P08AtanH3) = N3.frac (-134282884506627081741461742876032654426178867167824736764363328478986285) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-134282884506627081741461742876032654426178867167824736764363328478986285 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110639950658505077355040433832423703225000591167324870677839374039040114463 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G020082P08AtanDown ^ 2)) * q11EdgeS001G020082P08AtanH3)) = N3.frac (110639950658505077355040433832423703225000591167324870677839374039040114463) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110639950658505077355040433832423703225000591167324870677839374039040114463 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110639950658505077355040433832423703225000591167324870677839374039040114463 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G020082P08AtanDown ^ 2)) * q11EdgeS001G020082P08AtanH3)) = q11EdgeS001G020082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P08AtanDown ^ 2) 2 3 q11EdgeS001G020082P08AtanH3 q11EdgeS001G020082P08AtanH2 q11EdgeS001G020082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ad38afac824da267 : q11EdgeS001G020082P08AtanH1 = N3.frac (223141662086627192213988718789960651335436048119575352846697337620045676789693562933275728436936017) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G020082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P08AtanH1_exact : hsum (-q11EdgeS001G020082P08AtanDown ^ 2) 1 5 = q11EdgeS001G020082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G020082P08AtanDown = N3.frac (101372415001) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101372415001 : Int) * (101372415001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10276366523134969830001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanDown) = N3.frac (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P08AtanDown ^ 2) = (q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanDown) := pow_two q11EdgeS001G020082P08AtanDown
  have hBridge8 : (q11EdgeS001G020082P08AtanDown ^ 2) = N3.frac (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P08AtanDown ^ 2)) = N3.frac (-10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P08AtanH1 = N3.frac (223141662086627192213988718789960651335436048119575352846697337620045676789693562933275728436936017) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ad38afac824da267
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P08AtanH2 = N3.frac (110639950658505077355040433832423703225000591167324870677839374039040114463) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_97e6de0f756ffa35
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-10276366523134969830001 : Int) * (110639950658505077355040433832423703225000591167324870677839374039040114463 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-1136976685068366437488560357842320697847926727873187997742031201287394417273694819135290691404463 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P08AtanDown ^ 2)) * q11EdgeS001G020082P08AtanH2) = N3.frac (-1136976685068366437488560357842320697847926727873187997742031201287394417273694819135290691404463) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-1136976685068366437488560357842320697847926727873187997742031201287394417273694819135290691404463 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (223141662086627192213988718789960651335436048119575352846697337620045676789693562933275728436936017 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G020082P08AtanDown ^ 2)) * q11EdgeS001G020082P08AtanH2)) = N3.frac (223141662086627192213988718789960651335436048119575352846697337620045676789693562933275728436936017) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (223141662086627192213988718789960651335436048119575352846697337620045676789693562933275728436936017 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (223141662086627192213988718789960651335436048119575352846697337620045676789693562933275728436936017 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G020082P08AtanDown ^ 2)) * q11EdgeS001G020082P08AtanH2)) = q11EdgeS001G020082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P08AtanDown ^ 2) 1 4 q11EdgeS001G020082P08AtanH2 q11EdgeS001G020082P08AtanH1 q11EdgeS001G020082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7b748e3b1e6e1fe5 : q11EdgeS001G020082P08AtanH0 = N3.frac (811115626091192494345367246599807341699797361709165762247646077697778106717539614399856017973187660280544547584751656367423) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G020082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P08AtanH0_exact : hsum (-q11EdgeS001G020082P08AtanDown ^ 2) 0 6 = q11EdgeS001G020082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G020082P08AtanDown = N3.frac (101372415001) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101372415001 : Int) * (101372415001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10276366523134969830001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanDown) = N3.frac (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P08AtanDown ^ 2) = (q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanDown) := pow_two q11EdgeS001G020082P08AtanDown
  have hBridge8 : (q11EdgeS001G020082P08AtanDown ^ 2) = N3.frac (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P08AtanDown ^ 2)) = N3.frac (-10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P08AtanH0 = N3.frac (811115626091192494345367246599807341699797361709165762247646077697778106717539614399856017973187660280544547584751656367423) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7b748e3b1e6e1fe5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P08AtanH1 = N3.frac (223141662086627192213988718789960651335436048119575352846697337620045676789693562933275728436936017) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ad38afac824da267
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-10276366523134969830001 : Int) * (223141662086627192213988718789960651335436048119575352846697337620045676789693562933275728436936017 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-2293085506183711396247292581141398714059963032039644294011619612525894217765361908482268310055756621764951586663804046017 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P08AtanDown ^ 2)) * q11EdgeS001G020082P08AtanH1) = N3.frac (-2293085506183711396247292581141398714059963032039644294011619612525894217765361908482268310055756621764951586663804046017) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-2293085506183711396247292581141398714059963032039644294011619612525894217765361908482268310055756621764951586663804046017 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (811115626091192494345367246599807341699797361709165762247646077697778106717539614399856017973187660280544547584751656367423 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G020082P08AtanDown ^ 2)) * q11EdgeS001G020082P08AtanH1)) = N3.frac (811115626091192494345367246599807341699797361709165762247646077697778106717539614399856017973187660280544547584751656367423) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (811115626091192494345367246599807341699797361709165762247646077697778106717539614399856017973187660280544547584751656367423 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (811115626091192494345367246599807341699797361709165762247646077697778106717539614399856017973187660280544547584751656367423 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G020082P08AtanDown ^ 2)) * q11EdgeS001G020082P08AtanH1)) = q11EdgeS001G020082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P08AtanDown ^ 2) 0 5 q11EdgeS001G020082P08AtanH1 q11EdgeS001G020082P08AtanH0 q11EdgeS001G020082P08AtanH1_exact hBridge33
theorem q11EdgeS001G020082P08AtanP0_exact : (q11EdgeS001G020082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G020082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G020082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G020082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c116c08fec2c14a9 : q11EdgeS001G020082P08AtanP1 = N3.frac (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G020082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P08AtanP1_exact : (q11EdgeS001G020082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G020082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G020082P08AtanP1 = N3.frac (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c116c08fec2c14a9
  have hBridge2 : q11EdgeS001G020082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G020082P08AtanDown = N3.frac (101372415001) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101372415001 : Int) * (101372415001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10276366523134969830001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanDown) = N3.frac (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P08AtanDown ^ 2) = (q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanDown) := pow_two q11EdgeS001G020082P08AtanDown
  have hBridge10 : (q11EdgeS001G020082P08AtanDown ^ 2) = N3.frac (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10276366523134969830001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10276366523134969830001 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P08AtanP0 * (q11EdgeS001G020082P08AtanDown ^ 2)) = N3.frac (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10276366523134969830001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10276366523134969830001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P08AtanP0 * (q11EdgeS001G020082P08AtanDown ^ 2)) = q11EdgeS001G020082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P08AtanDown ^ 2) 0 q11EdgeS001G020082P08AtanP0 q11EdgeS001G020082P08AtanP1 q11EdgeS001G020082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1fb9249c2519294b : q11EdgeS001G020082P08AtanP2 = N3.frac (105603708917809108414292771768056498839660001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G020082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P08AtanP2_exact : (q11EdgeS001G020082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G020082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G020082P08AtanP2 = N3.frac (105603708917809108414292771768056498839660001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1fb9249c2519294b
  have hBridge2 : q11EdgeS001G020082P08AtanP1 = N3.frac (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c116c08fec2c14a9
  have hBridge3 : q11EdgeS001G020082P08AtanDown = N3.frac (101372415001) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101372415001 : Int) * (101372415001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10276366523134969830001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanDown) = N3.frac (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P08AtanDown ^ 2) = (q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanDown) := pow_two q11EdgeS001G020082P08AtanDown
  have hBridge10 : (q11EdgeS001G020082P08AtanDown ^ 2) = N3.frac (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10276366523134969830001 : Int) * (10276366523134969830001 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (105603708917809108414292771768056498839660001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P08AtanP1 * (q11EdgeS001G020082P08AtanDown ^ 2)) = N3.frac (105603708917809108414292771768056498839660001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (105603708917809108414292771768056498839660001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (105603708917809108414292771768056498839660001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P08AtanP1 * (q11EdgeS001G020082P08AtanDown ^ 2)) = q11EdgeS001G020082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P08AtanDown ^ 2) 1 q11EdgeS001G020082P08AtanP1 q11EdgeS001G020082P08AtanP2 q11EdgeS001G020082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2f5c5c9a70d183cf : q11EdgeS001G020082P08AtanP3 = N3.frac (1085222419041863394853227637562181799532648056829098687091609490001) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G020082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P08AtanP3_exact : (q11EdgeS001G020082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G020082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G020082P08AtanP3 = N3.frac (1085222419041863394853227637562181799532648056829098687091609490001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2f5c5c9a70d183cf
  have hBridge2 : q11EdgeS001G020082P08AtanP2 = N3.frac (105603708917809108414292771768056498839660001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1fb9249c2519294b
  have hBridge3 : q11EdgeS001G020082P08AtanDown = N3.frac (101372415001) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101372415001 : Int) * (101372415001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10276366523134969830001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanDown) = N3.frac (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P08AtanDown ^ 2) = (q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanDown) := pow_two q11EdgeS001G020082P08AtanDown
  have hBridge10 : (q11EdgeS001G020082P08AtanDown ^ 2) = N3.frac (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (105603708917809108414292771768056498839660001 : Int) * (10276366523134969830001 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1085222419041863394853227637562181799532648056829098687091609490001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P08AtanP2 * (q11EdgeS001G020082P08AtanDown ^ 2)) = N3.frac (1085222419041863394853227637562181799532648056829098687091609490001) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1085222419041863394853227637562181799532648056829098687091609490001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1085222419041863394853227637562181799532648056829098687091609490001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P08AtanP2 * (q11EdgeS001G020082P08AtanDown ^ 2)) = q11EdgeS001G020082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P08AtanDown ^ 2) 2 q11EdgeS001G020082P08AtanP2 q11EdgeS001G020082P08AtanP3 q11EdgeS001G020082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6d998d9131233d50 : q11EdgeS001G020082P08AtanP4 = N3.frac (11152143337197355011820193280847987248145124056289129049771054434142186462501913279320001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G020082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P08AtanP4_exact : (q11EdgeS001G020082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G020082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G020082P08AtanP4 = N3.frac (11152143337197355011820193280847987248145124056289129049771054434142186462501913279320001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6d998d9131233d50
  have hBridge2 : q11EdgeS001G020082P08AtanP3 = N3.frac (1085222419041863394853227637562181799532648056829098687091609490001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2f5c5c9a70d183cf
  have hBridge3 : q11EdgeS001G020082P08AtanDown = N3.frac (101372415001) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101372415001 : Int) * (101372415001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10276366523134969830001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanDown) = N3.frac (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P08AtanDown ^ 2) = (q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanDown) := pow_two q11EdgeS001G020082P08AtanDown
  have hBridge10 : (q11EdgeS001G020082P08AtanDown ^ 2) = N3.frac (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1085222419041863394853227637562181799532648056829098687091609490001 : Int) * (10276366523134969830001 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11152143337197355011820193280847987248145124056289129049771054434142186462501913279320001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P08AtanP3 * (q11EdgeS001G020082P08AtanDown ^ 2)) = N3.frac (11152143337197355011820193280847987248145124056289129049771054434142186462501913279320001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11152143337197355011820193280847987248145124056289129049771054434142186462501913279320001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11152143337197355011820193280847987248145124056289129049771054434142186462501913279320001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P08AtanP3 * (q11EdgeS001G020082P08AtanDown ^ 2)) = q11EdgeS001G020082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P08AtanDown ^ 2) 3 q11EdgeS001G020082P08AtanP3 q11EdgeS001G020082P08AtanP4 q11EdgeS001G020082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_843da2e52809921e : q11EdgeS001G020082P08AtanP5 = N3.frac (114603512451577602577983615352428010041464461985736736572348463904181423070225144604159533277173587963849150001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G020082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P08AtanP5_exact : (q11EdgeS001G020082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G020082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G020082P08AtanP5 = N3.frac (114603512451577602577983615352428010041464461985736736572348463904181423070225144604159533277173587963849150001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_843da2e52809921e
  have hBridge2 : q11EdgeS001G020082P08AtanP4 = N3.frac (11152143337197355011820193280847987248145124056289129049771054434142186462501913279320001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6d998d9131233d50
  have hBridge3 : q11EdgeS001G020082P08AtanDown = N3.frac (101372415001) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101372415001 : Int) * (101372415001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10276366523134969830001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanDown) = N3.frac (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P08AtanDown ^ 2) = (q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanDown) := pow_two q11EdgeS001G020082P08AtanDown
  have hBridge10 : (q11EdgeS001G020082P08AtanDown ^ 2) = N3.frac (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11152143337197355011820193280847987248145124056289129049771054434142186462501913279320001 : Int) * (10276366523134969830001 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (114603512451577602577983615352428010041464461985736736572348463904181423070225144604159533277173587963849150001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P08AtanP4 * (q11EdgeS001G020082P08AtanDown ^ 2)) = N3.frac (114603512451577602577983615352428010041464461985736736572348463904181423070225144604159533277173587963849150001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (114603512451577602577983615352428010041464461985736736572348463904181423070225144604159533277173587963849150001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (114603512451577602577983615352428010041464461985736736572348463904181423070225144604159533277173587963849150001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P08AtanP4 * (q11EdgeS001G020082P08AtanDown ^ 2)) = q11EdgeS001G020082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P08AtanDown ^ 2) 4 q11EdgeS001G020082P08AtanP4 q11EdgeS001G020082P08AtanP5 q11EdgeS001G020082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1f29d7113f40ae22 : q11EdgeS001G020082P08AtanP6 = N3.frac (1177707698791073750262096237414409637067093821262318282598649336177314247367842405507869661572870194055398760873529756032243318980001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G020082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P08AtanP6_exact : (q11EdgeS001G020082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G020082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G020082P08AtanP6 = N3.frac (1177707698791073750262096237414409637067093821262318282598649336177314247367842405507869661572870194055398760873529756032243318980001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1f29d7113f40ae22
  have hBridge2 : q11EdgeS001G020082P08AtanP5 = N3.frac (114603512451577602577983615352428010041464461985736736572348463904181423070225144604159533277173587963849150001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_843da2e52809921e
  have hBridge3 : q11EdgeS001G020082P08AtanDown = N3.frac (101372415001) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101372415001 : Int) * (101372415001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10276366523134969830001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanDown) = N3.frac (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P08AtanDown ^ 2) = (q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanDown) := pow_two q11EdgeS001G020082P08AtanDown
  have hBridge10 : (q11EdgeS001G020082P08AtanDown ^ 2) = N3.frac (10276366523134969830001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (114603512451577602577983615352428010041464461985736736572348463904181423070225144604159533277173587963849150001 : Int) * (10276366523134969830001 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1177707698791073750262096237414409637067093821262318282598649336177314247367842405507869661572870194055398760873529756032243318980001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P08AtanP5 * (q11EdgeS001G020082P08AtanDown ^ 2)) = N3.frac (1177707698791073750262096237414409637067093821262318282598649336177314247367842405507869661572870194055398760873529756032243318980001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1177707698791073750262096237414409637067093821262318282598649336177314247367842405507869661572870194055398760873529756032243318980001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1177707698791073750262096237414409637067093821262318282598649336177314247367842405507869661572870194055398760873529756032243318980001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P08AtanP5 * (q11EdgeS001G020082P08AtanDown ^ 2)) = q11EdgeS001G020082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P08AtanDown ^ 2) 5 q11EdgeS001G020082P08AtanP5 q11EdgeS001G020082P08AtanP6 q11EdgeS001G020082P08AtanP5_exact hBridge19
def q11EdgeS001G020082P08AtanSeries : QI := ⟨((99403623119417312380800770813511514006231240937748829840686218573058738356940335012440935299384918300252653285459813287449525480120426098728106317002733730193 : Rat) / (315 * 2 ^ 520)), ((99403623120406448855408984097439006286765981071665491556642446346146678347118811349674363825269496202075173327484399308476941024056619933936870563587798124143 : Rat) / (315 * 2 ^ 520))⟩
def q11EdgeS001G020082P08AtanShifted : QI := ⟨((99403623119417312380800770813511514006231240937748829840686218573058738356940335012440935299384918300252653285459813287449525480120426098728106317002733730193 : Rat) / (315 * 2 ^ 520)), ((99403623120406448855408984097439006286765981071665491556642446346146678347118811349674363825269496202075173327484399308476941024056619933936870563587798124143 : Rat) / (315 * 2 ^ 520))⟩
def q11EdgeS001G020082P08AtanPositive : QI := ⟨((30497554994650329656815678362198423188846405953596244882842046908696272929668531508259510743886778616448807430820195519791556742722697193463601593533686165035959981628971149 : Rat) / (6008148193359375 * 2 ^ 520)), ((30497554994669195937943879683633976690568417272054673434984302845737570708753244801551404584348704734209828773270251242658989077415785439063596211227298096854967894212880243 : Rat) / (6008148193359375 * 2 ^ 520))⟩
def q11EdgeS001G020082P08AtanValue : QI := ⟨((1626022190775 : Rat) / 1099511627776), ((1626022190777 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7806c4707e333d8f : q11EdgeS001G020082P08AtanSeries.lo = N3.frac (99403623119417312380800770813511514006231240937748829840686218573058738356940335012440935299384918300252653285459813287449525480120426098728106317002733730193) (((315 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e85f818dac69ecfe : q11EdgeS001G020082P08AtanSeries.hi = N3.frac (99403623120406448855408984097439006286765981071665491556642446346146678347118811349674363825269496202075173327484399308476941024056619933936870563587798124143) (((315 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P08AtanSeries_exact : atser q11EdgeS001G020082P08AtanRatio = q11EdgeS001G020082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G020082P08AtanRatio q11EdgeS001G020082P08AtanDown q11EdgeS001G020082P08AtanUp q11EdgeS001G020082P08AtanH0 q11EdgeS001G020082P08AtanP6 q11EdgeS001G020082P08AtanSeries
    q11EdgeS001G020082P08AtanDown_exact q11EdgeS001G020082P08AtanUp_exact q11EdgeS001G020082P08AtanH0_exact q11EdgeS001G020082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P08AtanDown = N3.frac (101372415001) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G020082P08AtanUp = N3.frac (50686207501) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G020082P08AtanH0 = N3.frac (811115626091192494345367246599807341699797361709165762247646077697778106717539614399856017973187660280544547584751656367423) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7b748e3b1e6e1fe5
  have hBridge7 : q11EdgeS001G020082P08AtanP6 = N3.frac (1177707698791073750262096237414409637067093821262318282598649336177314247367842405507869661572870194055398760873529756032243318980001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1f29d7113f40ae22
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (101372415001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101372415001 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G020082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (101372415001 : Int) * (811115626091192494345367246599807341699797361709165762247646077697778106717539614399856017973187660280544547584751656367423 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (82224749861912309007754914344068376009438470908786458316068876723749052889782491676599719808625294388811565964029237128800548492912423 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanH0) = N3.frac (82224749861912309007754914344068376009438470908786458316068876723749052889782491676599719808625294388811565964029237128800548492912423) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (101372415001 : Int) * (1177707698791073750262096237414409637067093821262318282598649336177314247367842405507869661572870194055398760873529756032243318980001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (119387073591721434205966652299374156946179227330006646626939877229039862805762892233109891504382419714487286371812619704222852868650281391395001 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanP6) = N3.frac (119387073591721434205966652299374156946179227330006646626939877229039862805762892233109891504382419714487286371812619704222852868650281391395001) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (119387073591721434205966652299374156946179227330006646626939877229039862805762892233109891504382419714487286371812619704222852868650281391395001 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (9183621045517033400458973253798012072783017486923588202072298248387681754289453248700760884952493824191329720908663054170988682203867799338077 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanP6) / (13 : Rat)) = N3.frac (9183621045517033400458973253798012072783017486923588202072298248387681754289453248700760884952493824191329720908663054170988682203867799338077) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : ((82224749861912309007754914344068376009438470908786458316068876723749052889782491676599719808625294388811565964029237128800548492912423 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (9183621045517033400458973253798012072783017486923588202072298248387681754289453248700760884952493824191329720908663054170988682203867799338077 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((315 * 2 ^ 520 : Nat) : Int) : Int) = (99403623119417312380800770813511514006231240937748829840686218573058738356940335012440935299384918300252653285459813287449525480120426098728106317002733730193 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanH0) - ((q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanP6) / (13 : Rat))) = N3.frac (99403623119417312380800770813511514006231240937748829840686218573058738356940335012440935299384918300252653285459813287449525480120426098728106317002733730193) (((315 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt37 : ((82224749861912309007754914344068376009438470908786458316068876723749052889782491676599719808625294388811565964029237128800548492912423 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (9183621045517033400458973253798012072783017486923588202072298248387681754289453248700760884952493824191329720908663054170988682203867799338077 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((315 * 2 ^ 520 : Nat) : Int) : Int) = (99403623119423098062059446544553803159381133685354683141702980433626043904836819251946137654931599779610173356569053825173697937844553821597894753716316718703 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanH0) + ((q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanP6) / (13 : Rat))) = N3.frac (99403623119423098062059446544553803159381133685354683141702980433626043904836819251946137654931599779610173356569053825173697937844553821597894753716316718703) (((315 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((50686207501 : Int) * 1099511627776 - (101372415001 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G020082P08AtanUp - q11EdgeS001G020082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt47 : ((99403623119423098062059446544553803159381133685354683141702980433626043904836819251946137654931599779610173356569053825173697937844553821597894753716316718703 : Int) * 1099511627776 + (1 : Int) * ((315 * 2 ^ 520 : Nat) : Int)) * (((315 * 2 ^ 520 : Nat) : Int) : Int) = (99403623120406448855408984097439006286765981071665491556642446346146678347118811349674363825269496202075173327484399308476941024056619933936870563587798124143 : Int) * ((315 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanH0) + ((q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G020082P08AtanUp - q11EdgeS001G020082P08AtanDown)) = N3.frac (99403623120406448855408984097439006286765981071665491556642446346146678347118811349674363825269496202075173327484399308476941024056619933936870563587798124143) (((315 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G020082P08AtanSeries.lo = N3.frac (99403623119417312380800770813511514006231240937748829840686218573058738356940335012440935299384918300252653285459813287449525480120426098728106317002733730193) (((315 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7806c4707e333d8f
  have hBridge52 : q11EdgeS001G020082P08AtanSeries.hi = N3.frac (99403623120406448855408984097439006286765981071665491556642446346146678347118811349674363825269496202075173327484399308476941024056619933936870563587798124143) (((315 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e85f818dac69ecfe
  have hInt53 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt54 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt55 : (99403623119417312380800770813511514006231240937748829840686218573058738356940335012440935299384918300252653285459813287449525480120426098728106317002733730193 : Int) * ((315 * 2 ^ 520 : Nat) : Int) = (99403623119417312380800770813511514006231240937748829840686218573058738356940335012440935299384918300252653285459813287449525480120426098728106317002733730193 : Int) * ((315 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanH0) - ((q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanP6) / (13 : Rat))) = q11EdgeS001G020082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt58 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt59 : (99403623120406448855408984097439006286765981071665491556642446346146678347118811349674363825269496202075173327484399308476941024056619933936870563587798124143 : Int) * ((315 * 2 ^ 520 : Nat) : Int) = (99403623120406448855408984097439006286765981071665491556642446346146678347118811349674363825269496202075173327484399308476941024056619933936870563587798124143 : Int) * ((315 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanH0) + ((q11EdgeS001G020082P08AtanDown * q11EdgeS001G020082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G020082P08AtanUp - q11EdgeS001G020082P08AtanDown)) = q11EdgeS001G020082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9b782902970c5c1a : q11EdgeS001G020082P08AtanShifted.lo = N3.frac (99403623119417312380800770813511514006231240937748829840686218573058738356940335012440935299384918300252653285459813287449525480120426098728106317002733730193) (((315 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f2367ce7e2afde6 : q11EdgeS001G020082P08AtanShifted.hi = N3.frac (99403623120406448855408984097439006286765981071665491556642446346146678347118811349674363825269496202075173327484399308476941024056619933936870563587798124143) (((315 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P08AtanShifted_exact : atanS q11EdgeS001G020082P08AtanReduced = q11EdgeS001G020082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G020082P08AtanReduced q11EdgeS001G020082P08AtanRatio q11EdgeS001G020082P08AtanIndex q11EdgeS001G020082P08AtanSeries q11EdgeS001G020082P08AtanShifted
    q11EdgeS001G020082P08AtanIndex_exact q11EdgeS001G020082P08AtanRatio_exact q11EdgeS001G020082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P08AtanSeries.lo = N3.frac (99403623119417312380800770813511514006231240937748829840686218573058738356940335012440935299384918300252653285459813287449525480120426098728106317002733730193) (((315 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7806c4707e333d8f
  have hBridge5 : q11EdgeS001G020082P08AtanSeries.hi = N3.frac (99403623120406448855408984097439006286765981071665491556642446346146678347118811349674363825269496202075173327484399308476941024056619933936870563587798124143) (((315 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e85f818dac69ecfe
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt8 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt9 : ((0 : Int) * ((315 * 2 ^ 520 : Nat) : Int) + (99403623119417312380800770813511514006231240937748829840686218573058738356940335012440935299384918300252653285459813287449525480120426098728106317002733730193 : Int) * 1) * (((315 * 2 ^ 520 : Nat) : Int) : Int) = (99403623119417312380800770813511514006231240937748829840686218573058738356940335012440935299384918300252653285459813287449525480120426098728106317002733730193 : Int) * 1 * ((315 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G020082P08AtanSeries.lo) = N3.frac (99403623119417312380800770813511514006231240937748829840686218573058738356940335012440935299384918300252653285459813287449525480120426098728106317002733730193) (((315 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt13 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : ((0 : Int) * ((315 * 2 ^ 520 : Nat) : Int) + (99403623120406448855408984097439006286765981071665491556642446346146678347118811349674363825269496202075173327484399308476941024056619933936870563587798124143 : Int) * 1) * (((315 * 2 ^ 520 : Nat) : Int) : Int) = (99403623120406448855408984097439006286765981071665491556642446346146678347118811349674363825269496202075173327484399308476941024056619933936870563587798124143 : Int) * 1 * ((315 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G020082P08AtanSeries.hi) = N3.frac (99403623120406448855408984097439006286765981071665491556642446346146678347118811349674363825269496202075173327484399308476941024056619933936870563587798124143) (((315 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G020082P08AtanShifted.lo = N3.frac (99403623119417312380800770813511514006231240937748829840686218573058738356940335012440935299384918300252653285459813287449525480120426098728106317002733730193) (((315 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b782902970c5c1a
  have hBridge17 : q11EdgeS001G020082P08AtanShifted.hi = N3.frac (99403623120406448855408984097439006286765981071665491556642446346146678347118811349674363825269496202075173327484399308476941024056619933936870563587798124143) (((315 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f2367ce7e2afde6
  have hInt18 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt19 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt20 : (99403623119417312380800770813511514006231240937748829840686218573058738356940335012440935299384918300252653285459813287449525480120426098728106317002733730193 : Int) * ((315 * 2 ^ 520 : Nat) : Int) = (99403623119417312380800770813511514006231240937748829840686218573058738356940335012440935299384918300252653285459813287449525480120426098728106317002733730193 : Int) * ((315 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G020082P08AtanSeries.lo) = q11EdgeS001G020082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt24 : (99403623120406448855408984097439006286765981071665491556642446346146678347118811349674363825269496202075173327484399308476941024056619933936870563587798124143 : Int) * ((315 * 2 ^ 520 : Nat) : Int) = (99403623120406448855408984097439006286765981071665491556642446346146678347118811349674363825269496202075173327484399308476941024056619933936870563587798124143 : Int) * ((315 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G020082P08AtanSeries.hi) = q11EdgeS001G020082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G020082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_43b3ec2212f236e4 : q11EdgeS001G020082P08AtanPositive.lo = N3.frac (30497554994650329656815678362198423188846405953596244882842046908696272929668531508259510743886778616448807430820195519791556742722697193463601593533686165035959981628971149) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4abf65cab0e78111 : q11EdgeS001G020082P08AtanPositive.hi = N3.frac (30497554994669195937943879683633976690568417272054673434984302845737570708753244801551404584348704734209828773270251242658989077415785439063596211227298096854967894212880243) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P08AtanPositive_exact : atanP q11EdgeS001G020082P08AtanMagnitude = q11EdgeS001G020082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G020082P08AtanMagnitude q11EdgeS001G020082P08AtanReduced q11EdgeS001G020082P08AtanShifted q11EdgeS001G020082P08AtanPositive
    q11EdgeS001G020082P08AtanReduced_exact q11EdgeS001G020082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P08AtanMagnitude = N3.frac (5766903564525647256991) (531695096850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (531695096850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531695096849999999999 rfl
  have hInt7 : (1 : Int) * 531695096850000000000 < (5766903564525647256991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5235208467675647256990 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G020082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G020082P08AtanShifted.lo = N3.frac (99403623119417312380800770813511514006231240937748829840686218573058738356940335012440935299384918300252653285459813287449525480120426098728106317002733730193) (((315 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b782902970c5c1a
  have hBridge24 : q11EdgeS001G020082P08AtanShifted.hi = N3.frac (99403623120406448855408984097439006286765981071665491556642446346146678347118811349674363825269496202075173327484399308476941024056619933936870563587798124143) (((315 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f2367ce7e2afde6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt33 : ((157079632679489661923 : Int) * ((315 * 2 ^ 520 : Nat) : Int) - (99403623120406448855408984097439006286765981071665491556642446346146678347118811349674363825269496202075173327484399308476941024056619933936870563587798124143 : Int) * 100000000000000000000) * (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) = (30497554994650329656815678362198423188846405953596244882842046908696272929668531508259510743886778616448807430820195519791556742722697193463601593533686165035959981628971149 : Int) * 100000000000000000000 * ((315 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G020082P08AtanShifted.hi) = N3.frac (30497554994650329656815678362198423188846405953596244882842046908696272929668531508259510743886778616448807430820195519791556742722697193463601593533686165035959981628971149) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt42 : (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt43 : ((314159265358979323847 : Int) * ((315 * 2 ^ 520 : Nat) : Int) - (99403623119417312380800770813511514006231240937748829840686218573058738356940335012440935299384918300252653285459813287449525480120426098728106317002733730193 : Int) * 200000000000000000000) * (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) = (30497554994669195937943879683633976690568417272054673434984302845737570708753244801551404584348704734209828773270251242658989077415785439063596211227298096854967894212880243 : Int) * 200000000000000000000 * ((315 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G020082P08AtanShifted.lo) = N3.frac (30497554994669195937943879683633976690568417272054673434984302845737570708753244801551404584348704734209828773270251242658989077415785439063596211227298096854967894212880243) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G020082P08AtanPositive.lo = N3.frac (30497554994650329656815678362198423188846405953596244882842046908696272929668531508259510743886778616448807430820195519791556742722697193463601593533686165035959981628971149) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43b3ec2212f236e4
  have hBridge46 : q11EdgeS001G020082P08AtanPositive.hi = N3.frac (30497554994669195937943879683633976690568417272054673434984302845737570708753244801551404584348704734209828773270251242658989077415785439063596211227298096854967894212880243) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4abf65cab0e78111
  have hInt47 : (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt48 : (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt49 : (30497554994650329656815678362198423188846405953596244882842046908696272929668531508259510743886778616448807430820195519791556742722697193463601593533686165035959981628971149 : Int) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) = (30497554994650329656815678362198423188846405953596244882842046908696272929668531508259510743886778616448807430820195519791556742722697193463601593533686165035959981628971149 : Int) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G020082P08AtanShifted.hi) = q11EdgeS001G020082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt52 : (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt53 : (30497554994669195937943879683633976690568417272054673434984302845737570708753244801551404584348704734209828773270251242658989077415785439063596211227298096854967894212880243 : Int) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) = (30497554994669195937943879683633976690568417272054673434984302845737570708753244801551404584348704734209828773270251242658989077415785439063596211227298096854967894212880243 : Int) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G020082P08AtanShifted.lo) = q11EdgeS001G020082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G020082P08AtanValue_exact : atanI q11EdgeS001G020082P08AtanArgument = q11EdgeS001G020082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G020082P08AtanArgument q11EdgeS001G020082P08AtanMagnitude q11EdgeS001G020082P08AtanPositive q11EdgeS001G020082P08AtanValue
    q11EdgeS001G020082P08AtanMagnitude_exact q11EdgeS001G020082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P08AtanArgument = N3.frac (5766903564525647256991) (531695096850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (531695096850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531695096849999999999 rfl
  have hInt7 : (0 : Int) * 531695096850000000000 ≤ (5766903564525647256991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5766903564525647256991 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G020082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G020082P08AtanPositive.lo = N3.frac (30497554994650329656815678362198423188846405953596244882842046908696272929668531508259510743886778616448807430820195519791556742722697193463601593533686165035959981628971149) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43b3ec2212f236e4
  have hBridge10 : q11EdgeS001G020082P08AtanPositive.hi = N3.frac (30497554994669195937943879683633976690568417272054673434984302845737570708753244801551404584348704734209828773270251242658989077415785439063596211227298096854967894212880243) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4abf65cab0e78111
  have hInt11 : 0 < ((6008148193359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt12 : (1626022190775 : Int) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) ≤ (30497554994650329656815678362198423188846405953596244882842046908696272929668531508259510743886778616448807430820195519791556742722697193463601593533686165035959981628971149 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20423144861386438236443688152743375824092169572190062837656675328296992222144344149552482389640142174192615568318323560043843781046496842672974456419016975665124117131034624 rfl
  have hInt13 : (30497554994650329656815678362198423188846405953596244882842046908696272929668531508259510743886778616448807430820195519791556742722697193463601593533686165035959981628971149 : Int) * 1099511627776 < ((1626022190775 : Int)+1) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 199215968359255544639406937270498834872675317881245336088060290708650695205105546212119192013054015857970541685304887314224935192581133562995267394051824334875882868965375 rfl
  have hBridge14 : (rdn q11EdgeS001G020082P08AtanPositive.lo) = N3.frac (1626022190775) 1099511627776 := root129_rdn_cert (1626022190775 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((6008148193359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt16 : ((1626022190777 : Int)-1) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) < (30497554994669195937943879683633976690568417272054673434984302845737570708753244801551404584348704734209828773270251242658989077415785439063596211227298096854967894212880243 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20544479504989009126000224820634984972050017035045471912989434126258109810430792485868318299655786785679525290189567688619269360869570743579070723779266758222926246280429567 rfl
  have hInt17 : (30497554994669195937943879683633976690568417272054673434984302845737570708753244801551404584348704734209828773270251242658989077415785439063596211227298096854967894212880243 : Int) * 1099511627776 ≤ (1626022190777 : Int) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 77881324756684655082870269378889686914827855025836260755301492747533106918657209896283281997409404371060819814060758738799355369507232656899000033802041777073753719570432 rfl
  have hBridge18 : (rup q11EdgeS001G020082P08AtanPositive.hi) = N3.frac (1626022190777) 1099511627776 := root129_rup_cert (1626022190777 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G020082P08AtanValue.lo = N3.frac (1626022190775) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G020082P08AtanValue.hi = N3.frac (1626022190777) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1626022190775 : Int) * 1099511627776 = (1626022190775 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G020082P08AtanPositive.lo) = q11EdgeS001G020082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1626022190777 : Int) * 1099511627776 = (1626022190777 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G020082P08AtanPositive.hi) = q11EdgeS001G020082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G020082P08 : EV := ⟨⟨((-909686322527 : Rat) / 1099511627776), ((-113710790061 : Rat) / 137438953472)⟩, ⟨((159182475805 : Rat) / 1099511627776), ((318364955151 : Rat) / 2199023255552)⟩, ⟨((1626022190775 : Rat) / 1099511627776), ((1626022190777 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G020082P08AtU_exact : edge q11EdgeS001G020082P08U q11EdgeS001G020082Y = q11EdgeS001G020082P08 := by
  refine q11Edge082_exact q11EdgeS001G020082P08U q11EdgeS001G020082Y q11EdgeS001G020082P08LogArgument q11EdgeS001G020082P08AtanArgument q11EdgeS001G020082P08LogValue q11EdgeS001G020082P08AtanValue q11EdgeS001G020082P08
    q11EdgeS001G020082P08LogArgument_exact q11EdgeS001G020082P08AtanArgument_exact q11EdgeS001G020082P08LogValue_exact q11EdgeS001G020082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P08U = N3.frac (5766903564525647256991) (5010781627963400045000) := rfl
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
  have hInt18 : (0 : Int) * 5010781627963400045000 ≤ (5766903564525647256991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5766903564525647256991 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G020082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002156325592680009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002156325592680008 rfl
  have hInt22 : (0 : Int) * 1002156325592680009 ≤ (106339019370000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106339019370000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G020082P08LogValue.lo = N3.frac (159182475805) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G020082P08LogValue.hi = N3.frac (318364955151) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (159182475805 : Int) * (1099511627776 : Int) = (159182475805 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P08LogValue.lo) = N3.frac (159182475805) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (318364955151 : Int) * (2199023255552 : Int) = (318364955151 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P08LogValue.hi) = N3.frac (318364955151) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G020082P08AtanValue.lo = N3.frac (1626022190775) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G020082P08AtanValue.hi = N3.frac (1626022190777) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((159182475805 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-940329151971 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P08LogValue.lo) - (1 : Rat)) = N3.frac (-940329151971) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5509412664192113223229421649920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5766903564525647256991 : Int) * (-940329151971 : Int) * (5509412664192113223229421649920000 : Int) = (-5422787538328938964046229331179261 : Int) * 5010781627963400045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P08LogValue.lo) - (1 : Rat))) = N3.frac (-5422787538328938964046229331179261) (5509412664192113223229421649920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (106339019370000000 : Int) * (1626022190775 : Int) * (8608457287800176911295971328 : Int) = (1350856290944316877435546875 : Int) * 1002156325592680009 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G020082Y * q11EdgeS001G020082P08AtanValue.lo) = N3.frac (1350856290944316877435546875) (8608457287800176911295971328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5509412664192113223229421649920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5509412664192113223229421649920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5422787538328938964046229331179261 : Int) * 8608457287800176911295971328 + (1350856290944316877435546875 : Int) * 5509412664192113223229421649920000) * (5509412664192113223229421649920000 : Int) = (-4558239512124576162487479331179261 : Int) * 5509412664192113223229421649920000 * 8608457287800176911295971328 := rfl
  have hBridge57 : ((q11EdgeS001G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P08AtanValue.lo)) = N3.frac (-4558239512124576162487479331179261) (5509412664192113223229421649920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((318364955151 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880658300401 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1880658300401) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5766903564525647256991 : Int) * (-1880658300401 : Int) * (11018825328384226446458843299840000 : Int) = (-10845575056237272406107141725353391 : Int) * 5010781627963400045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P08LogValue.hi) - (1 : Rat))) = N3.frac (-10845575056237272406107141725353391) (11018825328384226446458843299840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (106339019370000000 : Int) * (1626022190777 : Int) * (8608457287800176911295971328 : Int) = (1350856290945978424613203125 : Int) * 1002156325592680009 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G020082Y * q11EdgeS001G020082P08AtanValue.hi) = N3.frac (1350856290945978424613203125) (8608457287800176911295971328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10845575056237272406107141725353391 : Int) * 8608457287800176911295971328 + (1350856290945978424613203125 : Int) * 11018825328384226446458843299840000) * (11018825328384226446458843299840000 : Int) = (-9116479003826420022602241725353391 : Int) * 11018825328384226446458843299840000 * 8608457287800176911295971328 := rfl
  have hBridge77 : ((q11EdgeS001G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P08AtanValue.hi)) = N3.frac (-9116479003826420022602241725353391) (11018825328384226446458843299840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5509412664192113223229421649920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-909686322527 : Int) * 5509412664192113223229421649920000 ≤ (-4558239512124576162487479331179261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3632228965685342900736551985086464 rfl
  have hInt80 : (-4558239512124576162487479331179261 : Int) * 1099511627776 < ((-909686322527 : Int)+1) * 5509412664192113223229421649920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1877183698506770322492869664833535 rfl
  have hBridge81 : (rdn ((q11EdgeS001G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P08AtanValue.lo))) = N3.frac (-909686322527) 1099511627776 := root129_rdn_cert (-909686322527 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11018825328384226446458843299840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-909686320488 : Int)-1) * 11018825328384226446458843299840000 < (-9116479003826420022602241725353391 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5930076099639414376546895170371583 rfl
  have hInt84 : (-9116479003826420022602241725353391 : Int) * 1099511627776 ≤ (-909686320488 : Int) * 11018825328384226446458843299840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5088749228744812069911948129468416 rfl
  have hBridge85 : (rup ((q11EdgeS001G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P08AtanValue.hi))) = N3.frac (-909686320488) 1099511627776 := root129_rup_cert (-909686320488 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G020082P08.g.lo = N3.frac (-909686322527) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-909686322527 : Int) * 1099511627776 = (-909686322527 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P08AtanValue.lo))) = q11EdgeS001G020082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G020082P08.g.hi = N3.frac (-113710790061) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-909686320488 : Int) * 137438953472 = (-113710790061 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P08AtanValue.hi))) = q11EdgeS001G020082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G020082P08.l.lo = N3.frac (159182475805) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (159182475805 : Int) * 1099511627776 = (159182475805 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P08LogValue.lo) = q11EdgeS001G020082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G020082P08.l.hi = N3.frac (318364955151) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (318364955151 : Int) * 2199023255552 = (318364955151 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P08LogValue.hi) = q11EdgeS001G020082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G020082P08.a.lo = N3.frac (1626022190775) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1626022190775 : Int) * 1099511627776 = (1626022190775 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G020082P08AtanValue.lo = q11EdgeS001G020082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G020082P08.a.hi = N3.frac (1626022190777) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1626022190777 : Int) * 1099511627776 = (1626022190777 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G020082P08AtanValue.hi = q11EdgeS001G020082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G020082P08_exact : edge (q11EdgeS001G020082X - pinnedEdge 8) q11EdgeS001G020082Y = q11EdgeS001G020082P08 := by
  rw [q11EdgeS001G020082P08U_exact]
  exact q11EdgeS001G020082P08AtU_exact

end Li2Lean.P0.Q11Data
end
