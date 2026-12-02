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
def q11EdgeS001G020082E0U : Rat := ((12030380599479897313241 : Rat) / 5010781627963400045000)
def q11EdgeS001G020082E0LogArgument : Rat := ((145012757044356624334606305853973930473924081 : Rat) / 25107932523135541619802086076706002025000000)
def q11EdgeS001G020082E0AtanArgument : Rat := ((12030380599479897313241 : Rat) / 531695096850000000000)
theorem q11EdgeS001G020082E0U_exact : q11EdgeS001G020082X = q11EdgeS001G020082E0U := by
  have hBridge1 : q11EdgeS001G020082X = N3.frac (12030380599479897313241) (5010781627963400045000) := rfl
  have hBridge2 : q11EdgeS001G020082E0U = N3.frac (12030380599479897313241) (5010781627963400045000) := rfl
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12030380599479897313241 : Int) * 5010781627963400045000 = (12030380599479897313241 : Int) * 5010781627963400045000 := rfl
  have hBridge6 : q11EdgeS001G020082X = q11EdgeS001G020082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G020082E0LogArgument_exact : q11EdgeS001G020082E0U ^ 2 + q11EdgeS001G020082Y ^ 2 = q11EdgeS001G020082E0LogArgument := by
  have hBridge1 : q11EdgeS001G020082E0U = N3.frac (12030380599479897313241) (5010781627963400045000) := rfl
  have hInt2 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12030380599479897313241 : Int) * (12030380599479897313241 : Int) * (25107932523135541619802086076706002025000000 : Int) = (144730057368342293454683805853973930473924081 : Int) * 5010781627963400045000 * 5010781627963400045000 := rfl
  have hBridge6 : (q11EdgeS001G020082E0U * q11EdgeS001G020082E0U) = N3.frac (144730057368342293454683805853973930473924081) (25107932523135541619802086076706002025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082E0U ^ 2) = (q11EdgeS001G020082E0U * q11EdgeS001G020082E0U) := pow_two q11EdgeS001G020082E0U
  have hBridge8 : (q11EdgeS001G020082E0U ^ 2) = N3.frac (144730057368342293454683805853973930473924081) (25107932523135541619802086076706002025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((144730057368342293454683805853973930473924081 : Int) * 1004317300925421664792083443068240081 + (11307987040573235196900000000000000 : Int) * 25107932523135541619802086076706002025000000) * (25107932523135541619802086076706002025000000 : Int) = (145012757044356624334606305853973930473924081 : Int) * 25107932523135541619802086076706002025000000 * 1004317300925421664792083443068240081 := rfl
  have hBridge21 : ((q11EdgeS001G020082E0U ^ 2) + (q11EdgeS001G020082Y ^ 2)) = N3.frac (145012757044356624334606305853973930473924081) (25107932523135541619802086076706002025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G020082E0LogArgument = N3.frac (145012757044356624334606305853973930473924081) (25107932523135541619802086076706002025000000) := rfl
  have hInt23 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145012757044356624334606305853973930473924081 : Int) * 25107932523135541619802086076706002025000000 = (145012757044356624334606305853973930473924081 : Int) * 25107932523135541619802086076706002025000000 := rfl
  have hBridge26 : ((q11EdgeS001G020082E0U ^ 2) + (q11EdgeS001G020082Y ^ 2)) = q11EdgeS001G020082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G020082E0AtanArgument_exact : q11EdgeS001G020082E0U / q11EdgeS001G020082Y = q11EdgeS001G020082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G020082E0U = N3.frac (12030380599479897313241) (5010781627963400045000) := rfl
  have hBridge2 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (106339019370000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12030380599479897313241 : Int) * 1002156325592680009 * (531695096850000000000 : Int) = (12030380599479897313241 : Int) * 5010781627963400045000 * (106339019370000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G020082E0U / q11EdgeS001G020082Y) = N3.frac (12030380599479897313241) (531695096850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G020082E0AtanArgument = N3.frac (12030380599479897313241) (531695096850000000000) := rfl
  have hInt10 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12030380599479897313241 : Int) * 531695096850000000000 = (12030380599479897313241 : Int) * 531695096850000000000 := rfl
  have hBridge13 : (q11EdgeS001G020082E0U / q11EdgeS001G020082Y) = q11EdgeS001G020082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G020082E0LogK : Int := 3
def q11EdgeS001G020082E0LogDown : Rat := ((198447259147 : Rat) / 274877906944)
def q11EdgeS001G020082E0LogUp : Rat := ((793789036589 : Rat) / 1099511627776)
def q11EdgeS001G020082E0LogY : Rat := ((-76430647797 : Rat) / 473325166091)
theorem q11EdgeS001G020082E0LogK_exact : logRed q11EdgeS001G020082E0LogArgument = q11EdgeS001G020082E0LogK := by
  have hBridge1 : q11EdgeS001G020082E0LogArgument = N3.frac (145012757044356624334606305853973930473924081) (25107932523135541619802086076706002025000000) := rfl
  have hInt2 : (25107932523135541619802086076706002025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7751696895016796357439612844093613988770321 : Int) * 145012757044356624334606305853973930473924081 + (-44770509777448792963416924575588477404385308 : Int) * 25107932523135541619802086076706002025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G020082E0LogArgument.num = (145012757044356624334606305853973930473924081 : Int) ∧ q11EdgeS001G020082E0LogArgument.den = (25107932523135541619802086076706002025000000 : Nat) := N3.canonical hInt2 (7751696895016796357439612844093613988770321) (-44770509777448792963416924575588477404385308) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 145012757044356624334606305853973930473924081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (145012757044356624334606305853973930473924081 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 145012757044356624334606305853973930473924081 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25107932523135541619802086076706002025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25107932523135541619802086076706002025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25107932523135541619802086076706002025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100431730092542166479208344306824008100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145012757044356624334606305853973930473924081 : Int) * 1 * (100431730092542166479208344306824008100000000 : Int) = (145012757044356624334606305853973930473924081 : Int) * 25107932523135541619802086076706002025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G020082E0LogArgument / pow2z (2 : Int)) = N3.frac (145012757044356624334606305853973930473924081) (100431730092542166479208344306824008100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (100431730092542166479208344306824008100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100431730092542166479208344306824008099999999 rfl
  have hInt41 : (4 : Int) * 100431730092542166479208344306824008100000000 < (145012757044356624334606305853973930473924081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33311350762901207086985540334625759021772242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G020082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G020082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G020082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145012757044356624334606305853973930473924081 : Int) - (Nat.log2 25107932523135541619802086076706002025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G020082E0LogArgument (2) he hBridge42
theorem q11EdgeS001G020082E0LogDown_exact : rdn (q11EdgeS001G020082E0LogArgument / pow2z q11EdgeS001G020082E0LogK) = q11EdgeS001G020082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G020082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G020082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G020082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082E0LogArgument = N3.frac (145012757044356624334606305853973930473924081) (25107932523135541619802086076706002025000000) := rfl
  have hInt10 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200863460185084332958416688613648016200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145012757044356624334606305853973930473924081 : Int) * 1 * (200863460185084332958416688613648016200000000 : Int) = (145012757044356624334606305853973930473924081 : Int) * 25107932523135541619802086076706002025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082E0LogArgument / pow2z q11EdgeS001G020082E0LogK) = N3.frac (145012757044356624334606305853973930473924081) (200863460185084332958416688613648016200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200863460185084332958416688613648016200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (793789036588 : Int) * 200863460185084332958416688613648016200000000 ≤ (145012757044356624334606305853973930473924081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75973830197313117128145926117500696954873856 rfl
  have hInt18 : (145012757044356624334606305853973930473924081 : Int) * 1099511627776 < ((793789036588 : Int)+1) * 200863460185084332958416688613648016200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124889629987771215830270762496147319245126143 rfl
  have hBridge19 : (rdn (q11EdgeS001G020082E0LogArgument / pow2z q11EdgeS001G020082E0LogK)) = N3.frac (793789036588) 1099511627776 := root129_rdn_cert (793789036588 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G020082E0LogDown = N3.frac (198447259147) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (793789036588 : Int) * 274877906944 = (198447259147 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G020082E0LogArgument / pow2z q11EdgeS001G020082E0LogK)) = q11EdgeS001G020082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G020082E0LogUp_exact : rup (q11EdgeS001G020082E0LogArgument / pow2z q11EdgeS001G020082E0LogK) = q11EdgeS001G020082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G020082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G020082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G020082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082E0LogArgument = N3.frac (145012757044356624334606305853973930473924081) (25107932523135541619802086076706002025000000) := rfl
  have hInt10 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200863460185084332958416688613648016200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145012757044356624334606305853973930473924081 : Int) * 1 * (200863460185084332958416688613648016200000000 : Int) = (145012757044356624334606305853973930473924081 : Int) * 25107932523135541619802086076706002025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082E0LogArgument / pow2z q11EdgeS001G020082E0LogK) = N3.frac (145012757044356624334606305853973930473924081) (200863460185084332958416688613648016200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200863460185084332958416688613648016200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((793789036589 : Int)-1) * 200863460185084332958416688613648016200000000 < (145012757044356624334606305853973930473924081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75973830197313117128145926117500696954873855 rfl
  have hInt18 : (145012757044356624334606305853973930473924081 : Int) * 1099511627776 ≤ (793789036589 : Int) * 200863460185084332958416688613648016200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124889629987771215830270762496147319245126144 rfl
  have hBridge19 : (rup (q11EdgeS001G020082E0LogArgument / pow2z q11EdgeS001G020082E0LogK)) = N3.frac (793789036589) 1099511627776 := root129_rup_cert (793789036589 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G020082E0LogUp = N3.frac (793789036589) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (793789036589 : Int) * 1099511627776 = (793789036589 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G020082E0LogArgument / pow2z q11EdgeS001G020082E0LogK)) = q11EdgeS001G020082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G020082E0LogY_exact : logCoordinate q11EdgeS001G020082E0LogDown = q11EdgeS001G020082E0LogY := by
  have hBridge1 : q11EdgeS001G020082E0LogDown = N3.frac (198447259147) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((198447259147 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-76430647797 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G020082E0LogDown - (1 : Rat)) = N3.frac (-76430647797) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((198447259147 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (473325166091 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G020082E0LogDown + (1 : Rat)) = N3.frac (473325166091) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (473325166091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (473325166091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-76430647797 : Int) * 274877906944 * (473325166091 : Int) = (-76430647797 : Int) * 274877906944 * (473325166091 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G020082E0LogDown - (1 : Rat)) / (q11EdgeS001G020082E0LogDown + (1 : Rat))) = N3.frac (-76430647797) (473325166091) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G020082E0LogDown = ((q11EdgeS001G020082E0LogDown - (1 : Rat)) / (q11EdgeS001G020082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G020082E0LogDown = N3.frac (-76430647797) (473325166091) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G020082E0LogY = N3.frac (-76430647797) (473325166091) := rfl
  have hInt23 : (473325166091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (473325166091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-76430647797 : Int) * 473325166091 = (-76430647797 : Int) * 473325166091 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G020082E0LogDown = q11EdgeS001G020082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G020082E0LogH0 : Rat := ((31316748385315232812070256486391094007983126922612263143455590530148732816535915379021574211532352820442561272800092276 : Rat) / 31042640048382632608935740251851174094683353593385552648539825913388471343495837145078523179072927408299907420865297055)
def q11EdgeS001G020082E0LogH1 : Rat := ((140769451490647920735506226876018765214716875097236000400587123853718671110644587874033801594807 : Rat) / 415681514687244506904717188488042073175374110068366446588234382164098829674214582446724461720965)
def q11EdgeS001G020082E0LogH2 : Rat := ((126045945521586375224849320648140263067969157809826142258439656772188576 : Rat) / 618472317014317513204307047573495577127625932981764354487689237344642255)
def q11EdgeS001G020082E0LogH3 : Rat := ((563552830297787949246456615191585640641486141575 : Rat) / 3864818550431786133218302280732433308993990359997)
def q11EdgeS001G020082E0LogH4 : Rat := ((2516978636709821647001972 : Rat) / 22179634572652200885807819)
def q11EdgeS001G020082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G020082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G020082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G020082E0LogP1 : Rat := ((5841643922669060953209 : Rat) / 224036712855072736220281)
def q11EdgeS001G020082E0LogP2 : Rat := ((34124803719256373785969405050504935687397681 : Rat) / 50192448706906313418419510139382250766155718961)
def q11EdgeS001G020082E0LogP3 : Rat := ((199344952258868563991044001765127750882489006268314416098516108329 : Rat) / 11244951218442136603714673592245374129593198781486624627048895224448041)
def q11EdgeS001G020082E0LogP4 : Rat := ((1164502228877773641210871454493508710656260291240215195467217196687785868627041844177761 : Rat) / 2519281907195421253967982960533588322274994606474948161140814437358174725298270196646814919521)
def q11EdgeS001G020082E0LogP5 : Rat := ((6802607368258422243338264271207585168376194765827975024973505618758665444829216324711977297598144021499385049 : Rat) / 564411637243320592889740731851839528994242792607010048155269562061608569881742493546882239619507771059998316743005401)
def q11EdgeS001G020082E0LogP6 : Rat := ((39738409991090586993220123346299856742659839389552031234933378819181426429875007925123066055540442414782702103482165328291263172241 : Rat) / 126448927905143292605122889047528456665038573028486015548805709411845603094560191895246662602265711208991653007796651207985238306313108737681)
theorem q11EdgeS001G020082E0LogH6_exact : hsum (q11EdgeS001G020082E0LogY ^ 2) 6 0 = q11EdgeS001G020082E0LogH6 := by
  have hBridge1 : q11EdgeS001G020082E0LogY = N3.frac (-76430647797) (473325166091) := rfl
  have hInt2 : (473325166091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473325166091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224036712855072736220281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76430647797 : Int) * (-76430647797 : Int) * (224036712855072736220281 : Int) = (5841643922669060953209 : Int) * 473325166091 * 473325166091 := rfl
  have hBridge6 : (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogY) = N3.frac (5841643922669060953209) (224036712855072736220281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082E0LogY ^ 2) = (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogY) := pow_two q11EdgeS001G020082E0LogY
  have hBridge8 : (q11EdgeS001G020082E0LogY ^ 2) = N3.frac (5841643922669060953209) (224036712855072736220281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G020082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G020082E0LogH5_exact : hsum (q11EdgeS001G020082E0LogY ^ 2) 5 1 = q11EdgeS001G020082E0LogH5 := by
  have hBridge1 : q11EdgeS001G020082E0LogY = N3.frac (-76430647797) (473325166091) := rfl
  have hInt2 : (473325166091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473325166091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224036712855072736220281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76430647797 : Int) * (-76430647797 : Int) * (224036712855072736220281 : Int) = (5841643922669060953209 : Int) * 473325166091 * 473325166091 := rfl
  have hBridge6 : (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogY) = N3.frac (5841643922669060953209) (224036712855072736220281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082E0LogY ^ 2) = (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogY) := pow_two q11EdgeS001G020082E0LogY
  have hBridge8 : (q11EdgeS001G020082E0LogY ^ 2) = N3.frac (5841643922669060953209) (224036712855072736220281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (224036712855072736220281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5841643922669060953209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 224036712855072736220281 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G020082E0LogY ^ 2) * q11EdgeS001G020082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G020082E0LogY ^ 2) * q11EdgeS001G020082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G020082E0LogY ^ 2) * q11EdgeS001G020082E0LogH6)) = q11EdgeS001G020082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082E0LogY ^ 2) 5 0 q11EdgeS001G020082E0LogH6 q11EdgeS001G020082E0LogH5 q11EdgeS001G020082E0LogH6_exact hBridge32
theorem q11EdgeS001G020082E0LogH4_exact : hsum (q11EdgeS001G020082E0LogY ^ 2) 4 2 = q11EdgeS001G020082E0LogH4 := by
  have hBridge1 : q11EdgeS001G020082E0LogY = N3.frac (-76430647797) (473325166091) := rfl
  have hInt2 : (473325166091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473325166091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224036712855072736220281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76430647797 : Int) * (-76430647797 : Int) * (224036712855072736220281 : Int) = (5841643922669060953209 : Int) * 473325166091 * 473325166091 := rfl
  have hBridge6 : (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogY) = N3.frac (5841643922669060953209) (224036712855072736220281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082E0LogY ^ 2) = (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogY) := pow_two q11EdgeS001G020082E0LogY
  have hBridge8 : (q11EdgeS001G020082E0LogY ^ 2) = N3.frac (5841643922669060953209) (224036712855072736220281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082E0LogH4 = N3.frac (2516978636709821647001972) (22179634572652200885807819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (224036712855072736220281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2464403841405800098423091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5841643922669060953209 : Int) * (1 : Int) * (2464403841405800098423091 : Int) = (5841643922669060953209 : Int) * 224036712855072736220281 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G020082E0LogY ^ 2) * q11EdgeS001G020082E0LogH5) = N3.frac (5841643922669060953209) (2464403841405800098423091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2464403841405800098423091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22179634572652200885807819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2464403841405800098423091 + (5841643922669060953209 : Int) * 9) * (22179634572652200885807819 : Int) = (2516978636709821647001972 : Int) * 9 * 2464403841405800098423091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G020082E0LogY ^ 2) * q11EdgeS001G020082E0LogH5)) = N3.frac (2516978636709821647001972) (22179634572652200885807819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22179634572652200885807819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22179634572652200885807819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2516978636709821647001972 : Int) * 22179634572652200885807819 = (2516978636709821647001972 : Int) * 22179634572652200885807819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G020082E0LogY ^ 2) * q11EdgeS001G020082E0LogH5)) = q11EdgeS001G020082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082E0LogY ^ 2) 4 1 q11EdgeS001G020082E0LogH5 q11EdgeS001G020082E0LogH4 q11EdgeS001G020082E0LogH5_exact hBridge32
theorem q11EdgeS001G020082E0LogH3_exact : hsum (q11EdgeS001G020082E0LogY ^ 2) 3 3 = q11EdgeS001G020082E0LogH3 := by
  have hBridge1 : q11EdgeS001G020082E0LogY = N3.frac (-76430647797) (473325166091) := rfl
  have hInt2 : (473325166091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473325166091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224036712855072736220281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76430647797 : Int) * (-76430647797 : Int) * (224036712855072736220281 : Int) = (5841643922669060953209 : Int) * 473325166091 * 473325166091 := rfl
  have hBridge6 : (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogY) = N3.frac (5841643922669060953209) (224036712855072736220281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082E0LogY ^ 2) = (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogY) := pow_two q11EdgeS001G020082E0LogY
  have hBridge8 : (q11EdgeS001G020082E0LogY ^ 2) = N3.frac (5841643922669060953209) (224036712855072736220281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082E0LogH3 = N3.frac (563552830297787949246456615191585640641486141575) (3864818550431786133218302280732433308993990359997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082E0LogH4 = N3.frac (2516978636709821647001972) (22179634572652200885807819) := rfl
  have hInt19 : (224036712855072736220281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22179634572652200885807819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (552116935775969447602614611533204758427712908571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5841643922669060953209 : Int) * (2516978636709821647001972 : Int) * (552116935775969447602614611533204758427712908571 : Int) = (1633699217402643091977429094054411744824747572 : Int) * 224036712855072736220281 * 22179634572652200885807819 := rfl
  have hBridge23 : ((q11EdgeS001G020082E0LogY ^ 2) * q11EdgeS001G020082E0LogH4) = N3.frac (1633699217402643091977429094054411744824747572) (552116935775969447602614611533204758427712908571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (552116935775969447602614611533204758427712908571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3864818550431786133218302280732433308993990359997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 552116935775969447602614611533204758427712908571 + (1633699217402643091977429094054411744824747572 : Int) * 7) * (3864818550431786133218302280732433308993990359997 : Int) = (563552830297787949246456615191585640641486141575 : Int) * 7 * 552116935775969447602614611533204758427712908571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G020082E0LogY ^ 2) * q11EdgeS001G020082E0LogH4)) = N3.frac (563552830297787949246456615191585640641486141575) (3864818550431786133218302280732433308993990359997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3864818550431786133218302280732433308993990359997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3864818550431786133218302280732433308993990359997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (563552830297787949246456615191585640641486141575 : Int) * 3864818550431786133218302280732433308993990359997 = (563552830297787949246456615191585640641486141575 : Int) * 3864818550431786133218302280732433308993990359997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G020082E0LogY ^ 2) * q11EdgeS001G020082E0LogH4)) = q11EdgeS001G020082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082E0LogY ^ 2) 3 2 q11EdgeS001G020082E0LogH4 q11EdgeS001G020082E0LogH3 q11EdgeS001G020082E0LogH4_exact hBridge32
theorem q11EdgeS001G020082E0LogH2_exact : hsum (q11EdgeS001G020082E0LogY ^ 2) 2 4 = q11EdgeS001G020082E0LogH2 := by
  have hBridge1 : q11EdgeS001G020082E0LogY = N3.frac (-76430647797) (473325166091) := rfl
  have hInt2 : (473325166091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473325166091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224036712855072736220281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76430647797 : Int) * (-76430647797 : Int) * (224036712855072736220281 : Int) = (5841643922669060953209 : Int) * 473325166091 * 473325166091 := rfl
  have hBridge6 : (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogY) = N3.frac (5841643922669060953209) (224036712855072736220281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082E0LogY ^ 2) = (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogY) := pow_two q11EdgeS001G020082E0LogY
  have hBridge8 : (q11EdgeS001G020082E0LogY ^ 2) = N3.frac (5841643922669060953209) (224036712855072736220281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082E0LogH2 = N3.frac (126045945521586375224849320648140263067969157809826142258439656772188576) (618472317014317513204307047573495577127625932981764354487689237344642255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082E0LogH3 = N3.frac (563552830297787949246456615191585640641486141575) (3864818550431786133218302280732433308993990359997) := rfl
  have hInt19 : (224036712855072736220281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3864818550431786133218302280732433308993990359997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (123694463402863502640861409514699115425525186596352870897537847468928451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5841643922669060953209 : Int) * (563552830297787949246456615191585640641486141575 : Int) * (123694463402863502640861409514699115425525186596352870897537847468928451 : Int) = (470296423744574516797582226688229528488794242694654272180361860652025 : Int) * 224036712855072736220281 * 3864818550431786133218302280732433308993990359997 := rfl
  have hBridge23 : ((q11EdgeS001G020082E0LogY ^ 2) * q11EdgeS001G020082E0LogH3) = N3.frac (470296423744574516797582226688229528488794242694654272180361860652025) (123694463402863502640861409514699115425525186596352870897537847468928451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (123694463402863502640861409514699115425525186596352870897537847468928451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (618472317014317513204307047573495577127625932981764354487689237344642255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 123694463402863502640861409514699115425525186596352870897537847468928451 + (470296423744574516797582226688229528488794242694654272180361860652025 : Int) * 5) * (618472317014317513204307047573495577127625932981764354487689237344642255 : Int) = (126045945521586375224849320648140263067969157809826142258439656772188576 : Int) * 5 * 123694463402863502640861409514699115425525186596352870897537847468928451 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G020082E0LogY ^ 2) * q11EdgeS001G020082E0LogH3)) = N3.frac (126045945521586375224849320648140263067969157809826142258439656772188576) (618472317014317513204307047573495577127625932981764354487689237344642255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (618472317014317513204307047573495577127625932981764354487689237344642255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (618472317014317513204307047573495577127625932981764354487689237344642255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (126045945521586375224849320648140263067969157809826142258439656772188576 : Int) * 618472317014317513204307047573495577127625932981764354487689237344642255 = (126045945521586375224849320648140263067969157809826142258439656772188576 : Int) * 618472317014317513204307047573495577127625932981764354487689237344642255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G020082E0LogY ^ 2) * q11EdgeS001G020082E0LogH3)) = q11EdgeS001G020082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082E0LogY ^ 2) 2 3 q11EdgeS001G020082E0LogH3 q11EdgeS001G020082E0LogH2 q11EdgeS001G020082E0LogH3_exact hBridge32
theorem q11EdgeS001G020082E0LogH1_exact : hsum (q11EdgeS001G020082E0LogY ^ 2) 1 5 = q11EdgeS001G020082E0LogH1 := by
  have hBridge1 : q11EdgeS001G020082E0LogY = N3.frac (-76430647797) (473325166091) := rfl
  have hInt2 : (473325166091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473325166091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224036712855072736220281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76430647797 : Int) * (-76430647797 : Int) * (224036712855072736220281 : Int) = (5841643922669060953209 : Int) * 473325166091 * 473325166091 := rfl
  have hBridge6 : (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogY) = N3.frac (5841643922669060953209) (224036712855072736220281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082E0LogY ^ 2) = (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogY) := pow_two q11EdgeS001G020082E0LogY
  have hBridge8 : (q11EdgeS001G020082E0LogY ^ 2) = N3.frac (5841643922669060953209) (224036712855072736220281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082E0LogH1 = N3.frac (140769451490647920735506226876018765214716875097236000400587123853718671110644587874033801594807) (415681514687244506904717188488042073175374110068366446588234382164098829674214582446724461720965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082E0LogH2 = N3.frac (126045945521586375224849320648140263067969157809826142258439656772188576) (618472317014317513204307047573495577127625932981764354487689237344642255) := rfl
  have hInt19 : (224036712855072736220281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (618472317014317513204307047573495577127625932981764354487689237344642255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (138560504895748168968239062829347357725124703356122148862744794054699609891404860815574820573655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5841643922669060953209 : Int) * (126045945521586375224849320648140263067969157809826142258439656772188576 : Int) * (138560504895748168968239062829347357725124703356122148862744794054699609891404860815574820573655 : Int) = (736315531633250589089054682223802496530723913704617179280776599673020406413242352819660340384 : Int) * 224036712855072736220281 * 618472317014317513204307047573495577127625932981764354487689237344642255 := rfl
  have hBridge23 : ((q11EdgeS001G020082E0LogY ^ 2) * q11EdgeS001G020082E0LogH2) = N3.frac (736315531633250589089054682223802496530723913704617179280776599673020406413242352819660340384) (138560504895748168968239062829347357725124703356122148862744794054699609891404860815574820573655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (138560504895748168968239062829347357725124703356122148862744794054699609891404860815574820573655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (415681514687244506904717188488042073175374110068366446588234382164098829674214582446724461720965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 138560504895748168968239062829347357725124703356122148862744794054699609891404860815574820573655 + (736315531633250589089054682223802496530723913704617179280776599673020406413242352819660340384 : Int) * 3) * (415681514687244506904717188488042073175374110068366446588234382164098829674214582446724461720965 : Int) = (140769451490647920735506226876018765214716875097236000400587123853718671110644587874033801594807 : Int) * 3 * 138560504895748168968239062829347357725124703356122148862744794054699609891404860815574820573655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G020082E0LogY ^ 2) * q11EdgeS001G020082E0LogH2)) = N3.frac (140769451490647920735506226876018765214716875097236000400587123853718671110644587874033801594807) (415681514687244506904717188488042073175374110068366446588234382164098829674214582446724461720965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (415681514687244506904717188488042073175374110068366446588234382164098829674214582446724461720965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (415681514687244506904717188488042073175374110068366446588234382164098829674214582446724461720965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140769451490647920735506226876018765214716875097236000400587123853718671110644587874033801594807 : Int) * 415681514687244506904717188488042073175374110068366446588234382164098829674214582446724461720965 = (140769451490647920735506226876018765214716875097236000400587123853718671110644587874033801594807 : Int) * 415681514687244506904717188488042073175374110068366446588234382164098829674214582446724461720965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G020082E0LogY ^ 2) * q11EdgeS001G020082E0LogH2)) = q11EdgeS001G020082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082E0LogY ^ 2) 1 4 q11EdgeS001G020082E0LogH2 q11EdgeS001G020082E0LogH1 q11EdgeS001G020082E0LogH2_exact hBridge32
theorem q11EdgeS001G020082E0LogH0_exact : hsum (q11EdgeS001G020082E0LogY ^ 2) 0 6 = q11EdgeS001G020082E0LogH0 := by
  have hBridge1 : q11EdgeS001G020082E0LogY = N3.frac (-76430647797) (473325166091) := rfl
  have hInt2 : (473325166091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473325166091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224036712855072736220281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76430647797 : Int) * (-76430647797 : Int) * (224036712855072736220281 : Int) = (5841643922669060953209 : Int) * 473325166091 * 473325166091 := rfl
  have hBridge6 : (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogY) = N3.frac (5841643922669060953209) (224036712855072736220281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082E0LogY ^ 2) = (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogY) := pow_two q11EdgeS001G020082E0LogY
  have hBridge8 : (q11EdgeS001G020082E0LogY ^ 2) = N3.frac (5841643922669060953209) (224036712855072736220281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082E0LogH0 = N3.frac (31316748385315232812070256486391094007983126922612263143455590530148732816535915379021574211532352820442561272800092276) (31042640048382632608935740251851174094683353593385552648539825913388471343495837145078523179072927408299907420865297055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082E0LogH1 = N3.frac (140769451490647920735506226876018765214716875097236000400587123853718671110644587874033801594807) (415681514687244506904717188488042073175374110068366446588234382164098829674214582446724461720965) := rfl
  have hInt19 : (224036712855072736220281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (415681514687244506904717188488042073175374110068366446588234382164098829674214582446724461720965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31042640048382632608935740251851174094683353593385552648539825913388471343495837145078523179072927408299907420865297055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5841643922669060953209 : Int) * (140769451490647920735506226876018765214716875097236000400587123853718671110644587874033801594807 : Int) * (31042640048382632608935740251851174094683353593385552648539825913388471343495837145078523179072927408299907420865297055 : Int) = (274108336932600203134516234539919913299773329226710494915764616760261473040078233943051032459425412142653851934795221 : Int) * 224036712855072736220281 * 415681514687244506904717188488042073175374110068366446588234382164098829674214582446724461720965 := rfl
  have hBridge23 : ((q11EdgeS001G020082E0LogY ^ 2) * q11EdgeS001G020082E0LogH1) = N3.frac (274108336932600203134516234539919913299773329226710494915764616760261473040078233943051032459425412142653851934795221) (31042640048382632608935740251851174094683353593385552648539825913388471343495837145078523179072927408299907420865297055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31042640048382632608935740251851174094683353593385552648539825913388471343495837145078523179072927408299907420865297055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31042640048382632608935740251851174094683353593385552648539825913388471343495837145078523179072927408299907420865297055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31042640048382632608935740251851174094683353593385552648539825913388471343495837145078523179072927408299907420865297055 + (274108336932600203134516234539919913299773329226710494915764616760261473040078233943051032459425412142653851934795221 : Int) * 1) * (31042640048382632608935740251851174094683353593385552648539825913388471343495837145078523179072927408299907420865297055 : Int) = (31316748385315232812070256486391094007983126922612263143455590530148732816535915379021574211532352820442561272800092276 : Int) * 1 * 31042640048382632608935740251851174094683353593385552648539825913388471343495837145078523179072927408299907420865297055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G020082E0LogY ^ 2) * q11EdgeS001G020082E0LogH1)) = N3.frac (31316748385315232812070256486391094007983126922612263143455590530148732816535915379021574211532352820442561272800092276) (31042640048382632608935740251851174094683353593385552648539825913388471343495837145078523179072927408299907420865297055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31042640048382632608935740251851174094683353593385552648539825913388471343495837145078523179072927408299907420865297055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31042640048382632608935740251851174094683353593385552648539825913388471343495837145078523179072927408299907420865297055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31316748385315232812070256486391094007983126922612263143455590530148732816535915379021574211532352820442561272800092276 : Int) * 31042640048382632608935740251851174094683353593385552648539825913388471343495837145078523179072927408299907420865297055 = (31316748385315232812070256486391094007983126922612263143455590530148732816535915379021574211532352820442561272800092276 : Int) * 31042640048382632608935740251851174094683353593385552648539825913388471343495837145078523179072927408299907420865297055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G020082E0LogY ^ 2) * q11EdgeS001G020082E0LogH1)) = q11EdgeS001G020082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082E0LogY ^ 2) 0 5 q11EdgeS001G020082E0LogH1 q11EdgeS001G020082E0LogH0 q11EdgeS001G020082E0LogH1_exact hBridge32
theorem q11EdgeS001G020082E0LogP0_exact : (q11EdgeS001G020082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G020082E0LogP0 := by
  have hBridge1 : q11EdgeS001G020082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G020082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G020082E0LogP1_exact : (q11EdgeS001G020082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G020082E0LogP1 := by
  have hBridge1 : q11EdgeS001G020082E0LogP1 = N3.frac (5841643922669060953209) (224036712855072736220281) := rfl
  have hBridge2 : q11EdgeS001G020082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G020082E0LogY = N3.frac (-76430647797) (473325166091) := rfl
  have hInt4 : (473325166091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473325166091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224036712855072736220281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76430647797 : Int) * (-76430647797 : Int) * (224036712855072736220281 : Int) = (5841643922669060953209 : Int) * 473325166091 * 473325166091 := rfl
  have hBridge8 : (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogY) = N3.frac (5841643922669060953209) (224036712855072736220281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082E0LogY ^ 2) = (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogY) := pow_two q11EdgeS001G020082E0LogY
  have hBridge10 : (q11EdgeS001G020082E0LogY ^ 2) = N3.frac (5841643922669060953209) (224036712855072736220281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224036712855072736220281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (224036712855072736220281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5841643922669060953209 : Int) * (224036712855072736220281 : Int) = (5841643922669060953209 : Int) * 1 * 224036712855072736220281 := rfl
  have hBridge15 : (q11EdgeS001G020082E0LogP0 * (q11EdgeS001G020082E0LogY ^ 2)) = N3.frac (5841643922669060953209) (224036712855072736220281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (224036712855072736220281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (224036712855072736220281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5841643922669060953209 : Int) * 224036712855072736220281 = (5841643922669060953209 : Int) * 224036712855072736220281 := rfl
  have hBridge19 : (q11EdgeS001G020082E0LogP0 * (q11EdgeS001G020082E0LogY ^ 2)) = q11EdgeS001G020082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082E0LogY ^ 2) 0 q11EdgeS001G020082E0LogP0 q11EdgeS001G020082E0LogP1 q11EdgeS001G020082E0LogP0_exact hBridge19
theorem q11EdgeS001G020082E0LogP2_exact : (q11EdgeS001G020082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G020082E0LogP2 := by
  have hBridge1 : q11EdgeS001G020082E0LogP2 = N3.frac (34124803719256373785969405050504935687397681) (50192448706906313418419510139382250766155718961) := rfl
  have hBridge2 : q11EdgeS001G020082E0LogP1 = N3.frac (5841643922669060953209) (224036712855072736220281) := rfl
  have hBridge3 : q11EdgeS001G020082E0LogY = N3.frac (-76430647797) (473325166091) := rfl
  have hInt4 : (473325166091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473325166091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224036712855072736220281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76430647797 : Int) * (-76430647797 : Int) * (224036712855072736220281 : Int) = (5841643922669060953209 : Int) * 473325166091 * 473325166091 := rfl
  have hBridge8 : (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogY) = N3.frac (5841643922669060953209) (224036712855072736220281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082E0LogY ^ 2) = (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogY) := pow_two q11EdgeS001G020082E0LogY
  have hBridge10 : (q11EdgeS001G020082E0LogY ^ 2) = N3.frac (5841643922669060953209) (224036712855072736220281) := hBridge9.trans hBridge8
  have hInt11 : (224036712855072736220281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224036712855072736220281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50192448706906313418419510139382250766155718961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5841643922669060953209 : Int) * (5841643922669060953209 : Int) * (50192448706906313418419510139382250766155718961 : Int) = (34124803719256373785969405050504935687397681 : Int) * 224036712855072736220281 * 224036712855072736220281 := rfl
  have hBridge15 : (q11EdgeS001G020082E0LogP1 * (q11EdgeS001G020082E0LogY ^ 2)) = N3.frac (34124803719256373785969405050504935687397681) (50192448706906313418419510139382250766155718961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50192448706906313418419510139382250766155718961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50192448706906313418419510139382250766155718961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34124803719256373785969405050504935687397681 : Int) * 50192448706906313418419510139382250766155718961 = (34124803719256373785969405050504935687397681 : Int) * 50192448706906313418419510139382250766155718961 := rfl
  have hBridge19 : (q11EdgeS001G020082E0LogP1 * (q11EdgeS001G020082E0LogY ^ 2)) = q11EdgeS001G020082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082E0LogY ^ 2) 1 q11EdgeS001G020082E0LogP1 q11EdgeS001G020082E0LogP2 q11EdgeS001G020082E0LogP1_exact hBridge19
theorem q11EdgeS001G020082E0LogP3_exact : (q11EdgeS001G020082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G020082E0LogP3 := by
  have hBridge1 : q11EdgeS001G020082E0LogP3 = N3.frac (199344952258868563991044001765127750882489006268314416098516108329) (11244951218442136603714673592245374129593198781486624627048895224448041) := rfl
  have hBridge2 : q11EdgeS001G020082E0LogP2 = N3.frac (34124803719256373785969405050504935687397681) (50192448706906313418419510139382250766155718961) := rfl
  have hBridge3 : q11EdgeS001G020082E0LogY = N3.frac (-76430647797) (473325166091) := rfl
  have hInt4 : (473325166091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473325166091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224036712855072736220281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76430647797 : Int) * (-76430647797 : Int) * (224036712855072736220281 : Int) = (5841643922669060953209 : Int) * 473325166091 * 473325166091 := rfl
  have hBridge8 : (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogY) = N3.frac (5841643922669060953209) (224036712855072736220281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082E0LogY ^ 2) = (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogY) := pow_two q11EdgeS001G020082E0LogY
  have hBridge10 : (q11EdgeS001G020082E0LogY ^ 2) = N3.frac (5841643922669060953209) (224036712855072736220281) := hBridge9.trans hBridge8
  have hInt11 : (50192448706906313418419510139382250766155718961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224036712855072736220281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11244951218442136603714673592245374129593198781486624627048895224448041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34124803719256373785969405050504935687397681 : Int) * (5841643922669060953209 : Int) * (11244951218442136603714673592245374129593198781486624627048895224448041 : Int) = (199344952258868563991044001765127750882489006268314416098516108329 : Int) * 50192448706906313418419510139382250766155718961 * 224036712855072736220281 := rfl
  have hBridge15 : (q11EdgeS001G020082E0LogP2 * (q11EdgeS001G020082E0LogY ^ 2)) = N3.frac (199344952258868563991044001765127750882489006268314416098516108329) (11244951218442136603714673592245374129593198781486624627048895224448041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11244951218442136603714673592245374129593198781486624627048895224448041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11244951218442136603714673592245374129593198781486624627048895224448041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (199344952258868563991044001765127750882489006268314416098516108329 : Int) * 11244951218442136603714673592245374129593198781486624627048895224448041 = (199344952258868563991044001765127750882489006268314416098516108329 : Int) * 11244951218442136603714673592245374129593198781486624627048895224448041 := rfl
  have hBridge19 : (q11EdgeS001G020082E0LogP2 * (q11EdgeS001G020082E0LogY ^ 2)) = q11EdgeS001G020082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082E0LogY ^ 2) 2 q11EdgeS001G020082E0LogP2 q11EdgeS001G020082E0LogP3 q11EdgeS001G020082E0LogP2_exact hBridge19
theorem q11EdgeS001G020082E0LogP4_exact : (q11EdgeS001G020082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G020082E0LogP4 := by
  have hBridge1 : q11EdgeS001G020082E0LogP4 = N3.frac (1164502228877773641210871454493508710656260291240215195467217196687785868627041844177761) (2519281907195421253967982960533588322274994606474948161140814437358174725298270196646814919521) := rfl
  have hBridge2 : q11EdgeS001G020082E0LogP3 = N3.frac (199344952258868563991044001765127750882489006268314416098516108329) (11244951218442136603714673592245374129593198781486624627048895224448041) := rfl
  have hBridge3 : q11EdgeS001G020082E0LogY = N3.frac (-76430647797) (473325166091) := rfl
  have hInt4 : (473325166091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473325166091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224036712855072736220281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76430647797 : Int) * (-76430647797 : Int) * (224036712855072736220281 : Int) = (5841643922669060953209 : Int) * 473325166091 * 473325166091 := rfl
  have hBridge8 : (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogY) = N3.frac (5841643922669060953209) (224036712855072736220281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082E0LogY ^ 2) = (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogY) := pow_two q11EdgeS001G020082E0LogY
  have hBridge10 : (q11EdgeS001G020082E0LogY ^ 2) = N3.frac (5841643922669060953209) (224036712855072736220281) := hBridge9.trans hBridge8
  have hInt11 : (11244951218442136603714673592245374129593198781486624627048895224448041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224036712855072736220281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2519281907195421253967982960533588322274994606474948161140814437358174725298270196646814919521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (199344952258868563991044001765127750882489006268314416098516108329 : Int) * (5841643922669060953209 : Int) * (2519281907195421253967982960533588322274994606474948161140814437358174725298270196646814919521 : Int) = (1164502228877773641210871454493508710656260291240215195467217196687785868627041844177761 : Int) * 11244951218442136603714673592245374129593198781486624627048895224448041 * 224036712855072736220281 := rfl
  have hBridge15 : (q11EdgeS001G020082E0LogP3 * (q11EdgeS001G020082E0LogY ^ 2)) = N3.frac (1164502228877773641210871454493508710656260291240215195467217196687785868627041844177761) (2519281907195421253967982960533588322274994606474948161140814437358174725298270196646814919521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2519281907195421253967982960533588322274994606474948161140814437358174725298270196646814919521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2519281907195421253967982960533588322274994606474948161140814437358174725298270196646814919521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1164502228877773641210871454493508710656260291240215195467217196687785868627041844177761 : Int) * 2519281907195421253967982960533588322274994606474948161140814437358174725298270196646814919521 = (1164502228877773641210871454493508710656260291240215195467217196687785868627041844177761 : Int) * 2519281907195421253967982960533588322274994606474948161140814437358174725298270196646814919521 := rfl
  have hBridge19 : (q11EdgeS001G020082E0LogP3 * (q11EdgeS001G020082E0LogY ^ 2)) = q11EdgeS001G020082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082E0LogY ^ 2) 3 q11EdgeS001G020082E0LogP3 q11EdgeS001G020082E0LogP4 q11EdgeS001G020082E0LogP3_exact hBridge19
theorem q11EdgeS001G020082E0LogP5_exact : (q11EdgeS001G020082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G020082E0LogP5 := by
  have hBridge1 : q11EdgeS001G020082E0LogP5 = N3.frac (6802607368258422243338264271207585168376194765827975024973505618758665444829216324711977297598144021499385049) (564411637243320592889740731851839528994242792607010048155269562061608569881742493546882239619507771059998316743005401) := rfl
  have hBridge2 : q11EdgeS001G020082E0LogP4 = N3.frac (1164502228877773641210871454493508710656260291240215195467217196687785868627041844177761) (2519281907195421253967982960533588322274994606474948161140814437358174725298270196646814919521) := rfl
  have hBridge3 : q11EdgeS001G020082E0LogY = N3.frac (-76430647797) (473325166091) := rfl
  have hInt4 : (473325166091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473325166091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224036712855072736220281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76430647797 : Int) * (-76430647797 : Int) * (224036712855072736220281 : Int) = (5841643922669060953209 : Int) * 473325166091 * 473325166091 := rfl
  have hBridge8 : (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogY) = N3.frac (5841643922669060953209) (224036712855072736220281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082E0LogY ^ 2) = (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogY) := pow_two q11EdgeS001G020082E0LogY
  have hBridge10 : (q11EdgeS001G020082E0LogY ^ 2) = N3.frac (5841643922669060953209) (224036712855072736220281) := hBridge9.trans hBridge8
  have hInt11 : (2519281907195421253967982960533588322274994606474948161140814437358174725298270196646814919521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224036712855072736220281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (564411637243320592889740731851839528994242792607010048155269562061608569881742493546882239619507771059998316743005401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1164502228877773641210871454493508710656260291240215195467217196687785868627041844177761 : Int) * (5841643922669060953209 : Int) * (564411637243320592889740731851839528994242792607010048155269562061608569881742493546882239619507771059998316743005401 : Int) = (6802607368258422243338264271207585168376194765827975024973505618758665444829216324711977297598144021499385049 : Int) * 2519281907195421253967982960533588322274994606474948161140814437358174725298270196646814919521 * 224036712855072736220281 := rfl
  have hBridge15 : (q11EdgeS001G020082E0LogP4 * (q11EdgeS001G020082E0LogY ^ 2)) = N3.frac (6802607368258422243338264271207585168376194765827975024973505618758665444829216324711977297598144021499385049) (564411637243320592889740731851839528994242792607010048155269562061608569881742493546882239619507771059998316743005401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (564411637243320592889740731851839528994242792607010048155269562061608569881742493546882239619507771059998316743005401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (564411637243320592889740731851839528994242792607010048155269562061608569881742493546882239619507771059998316743005401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6802607368258422243338264271207585168376194765827975024973505618758665444829216324711977297598144021499385049 : Int) * 564411637243320592889740731851839528994242792607010048155269562061608569881742493546882239619507771059998316743005401 = (6802607368258422243338264271207585168376194765827975024973505618758665444829216324711977297598144021499385049 : Int) * 564411637243320592889740731851839528994242792607010048155269562061608569881742493546882239619507771059998316743005401 := rfl
  have hBridge19 : (q11EdgeS001G020082E0LogP4 * (q11EdgeS001G020082E0LogY ^ 2)) = q11EdgeS001G020082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082E0LogY ^ 2) 4 q11EdgeS001G020082E0LogP4 q11EdgeS001G020082E0LogP5 q11EdgeS001G020082E0LogP4_exact hBridge19
theorem q11EdgeS001G020082E0LogP6_exact : (q11EdgeS001G020082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G020082E0LogP6 := by
  have hBridge1 : q11EdgeS001G020082E0LogP6 = N3.frac (39738409991090586993220123346299856742659839389552031234933378819181426429875007925123066055540442414782702103482165328291263172241) (126448927905143292605122889047528456665038573028486015548805709411845603094560191895246662602265711208991653007796651207985238306313108737681) := rfl
  have hBridge2 : q11EdgeS001G020082E0LogP5 = N3.frac (6802607368258422243338264271207585168376194765827975024973505618758665444829216324711977297598144021499385049) (564411637243320592889740731851839528994242792607010048155269562061608569881742493546882239619507771059998316743005401) := rfl
  have hBridge3 : q11EdgeS001G020082E0LogY = N3.frac (-76430647797) (473325166091) := rfl
  have hInt4 : (473325166091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473325166091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224036712855072736220281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76430647797 : Int) * (-76430647797 : Int) * (224036712855072736220281 : Int) = (5841643922669060953209 : Int) * 473325166091 * 473325166091 := rfl
  have hBridge8 : (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogY) = N3.frac (5841643922669060953209) (224036712855072736220281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082E0LogY ^ 2) = (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogY) := pow_two q11EdgeS001G020082E0LogY
  have hBridge10 : (q11EdgeS001G020082E0LogY ^ 2) = N3.frac (5841643922669060953209) (224036712855072736220281) := hBridge9.trans hBridge8
  have hInt11 : (564411637243320592889740731851839528994242792607010048155269562061608569881742493546882239619507771059998316743005401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224036712855072736220281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (126448927905143292605122889047528456665038573028486015548805709411845603094560191895246662602265711208991653007796651207985238306313108737681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6802607368258422243338264271207585168376194765827975024973505618758665444829216324711977297598144021499385049 : Int) * (5841643922669060953209 : Int) * (126448927905143292605122889047528456665038573028486015548805709411845603094560191895246662602265711208991653007796651207985238306313108737681 : Int) = (39738409991090586993220123346299856742659839389552031234933378819181426429875007925123066055540442414782702103482165328291263172241 : Int) * 564411637243320592889740731851839528994242792607010048155269562061608569881742493546882239619507771059998316743005401 * 224036712855072736220281 := rfl
  have hBridge15 : (q11EdgeS001G020082E0LogP5 * (q11EdgeS001G020082E0LogY ^ 2)) = N3.frac (39738409991090586993220123346299856742659839389552031234933378819181426429875007925123066055540442414782702103482165328291263172241) (126448927905143292605122889047528456665038573028486015548805709411845603094560191895246662602265711208991653007796651207985238306313108737681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (126448927905143292605122889047528456665038573028486015548805709411845603094560191895246662602265711208991653007796651207985238306313108737681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (126448927905143292605122889047528456665038573028486015548805709411845603094560191895246662602265711208991653007796651207985238306313108737681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39738409991090586993220123346299856742659839389552031234933378819181426429875007925123066055540442414782702103482165328291263172241 : Int) * 126448927905143292605122889047528456665038573028486015548805709411845603094560191895246662602265711208991653007796651207985238306313108737681 = (39738409991090586993220123346299856742659839389552031234933378819181426429875007925123066055540442414782702103482165328291263172241 : Int) * 126448927905143292605122889047528456665038573028486015548805709411845603094560191895246662602265711208991653007796651207985238306313108737681 := rfl
  have hBridge19 : (q11EdgeS001G020082E0LogP5 * (q11EdgeS001G020082E0LogY ^ 2)) = q11EdgeS001G020082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082E0LogY ^ 2) 5 q11EdgeS001G020082E0LogP5 q11EdgeS001G020082E0LogP6 q11EdgeS001G020082E0LogP5_exact hBridge19
def q11EdgeS001G020082E0LogPositive : QI := ⟨((1928145245557 : Rat) / 1099511627776), ((1928145245789 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G020082E0LogPositive_exact : logPos q11EdgeS001G020082E0LogArgument q11EdgeS001G020082E0LogK = q11EdgeS001G020082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G020082E0LogArgument q11EdgeS001G020082E0LogK q11EdgeS001G020082E0LogDown q11EdgeS001G020082E0LogUp q11EdgeS001G020082E0LogY q11EdgeS001G020082E0LogH0 q11EdgeS001G020082E0LogP6 q11EdgeS001G020082E0LogPositive
    q11EdgeS001G020082E0LogDown_exact q11EdgeS001G020082E0LogUp_exact q11EdgeS001G020082E0LogY_exact q11EdgeS001G020082E0LogH0_exact q11EdgeS001G020082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082E0LogDown = N3.frac (198447259147) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G020082E0LogUp = N3.frac (793789036589) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G020082E0LogY = N3.frac (-76430647797) (473325166091) := rfl
  have hBridge7 : q11EdgeS001G020082E0LogH0 = N3.frac (31316748385315232812070256486391094007983126922612263143455590530148732816535915379021574211532352820442561272800092276) (31042640048382632608935740251851174094683353593385552648539825913388471343495837145078523179072927408299907420865297055) := rfl
  have hBridge8 : q11EdgeS001G020082E0LogP6 = N3.frac (39738409991090586993220123346299856742659839389552031234933378819181426429875007925123066055540442414782702103482165328291263172241) (126448927905143292605122889047528456665038573028486015548805709411845603094560191895246662602265711208991653007796651207985238306313108737681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (198447259147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198447259146 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G020082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (473325166091 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 473325166090 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-76430647797 : Int) * 1 < (0 : Int) * 473325166091 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76430647796 rfl
  have hBridge16 : q11EdgeS001G020082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G020082E0LogY) = N3.frac (76430647797) (473325166091) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-76430647797) (473325166091))
  have hInt18 : (473325166091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (31042640048382632608935740251851174094683353593385552648539825913388471343495837145078523179072927408299907420865297055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14693262756803837855544341905453491148579354899642098386369938049082823979264761029261379246971686700935139851920990167495928162005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-76430647797 : Int) * (31316748385315232812070256486391094007983126922612263143455590530148732816535915379021574211532352820442561272800092276 : Int) * (14693262756803837855544341905453491148579354899642098386369938049082823979264761029261379246971686700935139851920990167495928162005 : Int) = (-2393559365985297005878399663930812429721675480140926359510538325320446307926512365934993701026127234089984982309975888736056115972 : Int) * 473325166091 * 31042640048382632608935740251851174094683353593385552648539825913388471343495837145078523179072927408299907420865297055 := rfl
  have hBridge22 : (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogH0) = N3.frac (-2393559365985297005878399663930812429721675480140926359510538325320446307926512365934993701026127234089984982309975888736056115972) (14693262756803837855544341905453491148579354899642098386369938049082823979264761029261379246971686700935139851920990167495928162005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14693262756803837855544341905453491148579354899642098386369938049082823979264761029261379246971686700935139851920990167495928162005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14693262756803837855544341905453491148579354899642098386369938049082823979264761029261379246971686700935139851920990167495928162005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2393559365985297005878399663930812429721675480140926359510538325320446307926512365934993701026127234089984982309975888736056115972 : Int) * (14693262756803837855544341905453491148579354899642098386369938049082823979264761029261379246971686700935139851920990167495928162005 : Int) = (-4787118731970594011756799327861624859443350960281852719021076650640892615853024731869987402052254468179969964619951777472112231944 : Int) * 1 * 14693262756803837855544341905453491148579354899642098386369938049082823979264761029261379246971686700935139851920990167495928162005 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogH0)) = N3.frac (-4787118731970594011756799327861624859443350960281852719021076650640892615853024731869987402052254468179969964619951777472112231944) (14693262756803837855544341905453491148579354899642098386369938049082823979264761029261379246971686700935139851920990167495928162005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (473325166091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (126448927905143292605122889047528456665038573028486015548805709411845603094560191895246662602265711208991653007796651207985238306313108737681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59851459802730833665474403535887171544028278531629776183909270924050902007580766407414458649630856030910214572547989650973208706811867727113402675174971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (76430647797 : Int) * (39738409991090586993220123346299856742659839389552031234933378819181426429875007925123066055540442414782702103482165328291263172241 : Int) * (59851459802730833665474403535887171544028278531629776183909270924050902007580766407414458649630856030910214572547989650973208706811867727113402675174971 : Int) = (3037232418041830562400796474373941413849789849359438780923136039288035351305843849457664809571777594693816890759216425477554415349788818203077 : Int) * 473325166091 * 126448927905143292605122889047528456665038573028486015548805709411845603094560191895246662602265711208991653007796651207985238306313108737681 := rfl
  have hBridge32 : ((-q11EdgeS001G020082E0LogY) * q11EdgeS001G020082E0LogP6) = N3.frac (3037232418041830562400796474373941413849789849359438780923136039288035351305843849457664809571777594693816890759216425477554415349788818203077) (59851459802730833665474403535887171544028278531629776183909270924050902007580766407414458649630856030910214572547989650973208706811867727113402675174971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (473325166091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (473325166091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (224036712855072736220281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-76430647797 : Int) * (-76430647797 : Int) * (224036712855072736220281 : Int) = (5841643922669060953209 : Int) * 473325166091 * 473325166091 := rfl
  have hBridge37 : (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogY) = N3.frac (5841643922669060953209) (224036712855072736220281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G020082E0LogY ^ 2) = (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogY) := pow_two q11EdgeS001G020082E0LogY
  have hBridge39 : (q11EdgeS001G020082E0LogY ^ 2) = N3.frac (5841643922669060953209) (224036712855072736220281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (224036712855072736220281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (224036712855072736220281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 224036712855072736220281 - (5841643922669060953209 : Int) * 1) * (224036712855072736220281 : Int) = (218195068932403675267072 : Int) * 1 * 224036712855072736220281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G020082E0LogY ^ 2)) = N3.frac (218195068932403675267072) (224036712855072736220281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (59851459802730833665474403535887171544028278531629776183909270924050902007580766407414458649630856030910214572547989650973208706811867727113402675174971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (224036712855072736220281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (58290863273867873812002920012262766797435393011130493793920238139918704773080957728594028764310305033404852413221509552478948134111048057144179899236352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (218195068932403675267072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3037232418041830562400796474373941413849789849359438780923136039288035351305843849457664809571777594693816890759216425477554415349788818203077 : Int) * 224036712855072736220281 * (58290863273867873812002920012262766797435393011130493793920238139918704773080957728594028764310305033404852413221509552478948134111048057144179899236352 : Int) = (3037232418041830562400796474373941413849789849359438780923136039288035351305843849457664809571777594693816890759216425477554415349788818203077 : Int) * 59851459802730833665474403535887171544028278531629776183909270924050902007580766407414458649630856030910214572547989650973208706811867727113402675174971 * (218195068932403675267072 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G020082E0LogY) * q11EdgeS001G020082E0LogP6) / ((1 : Rat) - (q11EdgeS001G020082E0LogY ^ 2))) = N3.frac (3037232418041830562400796474373941413849789849359438780923136039288035351305843849457664809571777594693816890759216425477554415349788818203077) (58290863273867873812002920012262766797435393011130493793920238139918704773080957728594028764310305033404852413221509552478948134111048057144179899236352) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (58290863273867873812002920012262766797435393011130493793920238139918704773080957728594028764310305033404852413221509552478948134111048057144179899236352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (29145431636933936906001460006131383398717696505565246896960119069959352386540478864297014382155152516702426206610754776239474067055524028572089949618176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3037232418041830562400796474373941413849789849359438780923136039288035351305843849457664809571777594693816890759216425477554415349788818203077 : Int) * (29145431636933936906001460006131383398717696505565246896960119069959352386540478864297014382155152516702426206610754776239474067055524028572089949618176 : Int) = (3037232418041830562400796474373941413849789849359438780923136039288035351305843849457664809571777594693816890759216425477554415349788818203077 : Int) * 1 * 58290863273867873812002920012262766797435393011130493793920238139918704773080957728594028764310305033404852413221509552478948134111048057144179899236352 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G020082E0LogY) * q11EdgeS001G020082E0LogP6) / ((1 : Rat) - (q11EdgeS001G020082E0LogY ^ 2)))) = N3.frac (3037232418041830562400796474373941413849789849359438780923136039288035351305843849457664809571777594693816890759216425477554415349788818203077) (29145431636933936906001460006131383398717696505565246896960119069959352386540478864297014382155152516702426206610754776239474067055524028572089949618176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G020082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G020082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G020082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G020082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((793789036589 : Int) * 274877906944 - (198447259147 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G020082E0LogUp - q11EdgeS001G020082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (793789036588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (198447259147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (793789036588 : Int) = (1 : Int) * 1099511627776 * (198447259147 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G020082E0LogUp - q11EdgeS001G020082E0LogDown) / q11EdgeS001G020082E0LogDown) = N3.frac (1) (793789036588) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (14693262756803837855544341905453491148579354899642098386369938049082823979264761029261379246971686700935139851920990167495928162005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (29145431636933936906001460006131383398717696505565246896960119069959352386540478864297014382155152516702426206610754776239474067055524028572089949618176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1602998740031366529830080300337226086929473307806088579332806548847764381259726337536335791018533388418633441363591512693171073688053821571464947228999680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4787118731970594011756799327861624859443350960281852719021076650640892615853024731869987402052254468179969964619951777472112231944 : Int) * 29145431636933936906001460006131383398717696505565246896960119069959352386540478864297014382155152516702426206610754776239474067055524028572089949618176 - (3037232418041830562400796474373941413849789849359438780923136039288035351305843849457664809571777594693816890759216425477554415349788818203077 : Int) * 14693262756803837855544341905453491148579354899642098386369938049082823979264761029261379246971686700935139851920990167495928162005) * (1602998740031366529830080300337226086929473307806088579332806548847764381259726337536335791018533388418633441363591512693171073688053821571464947228999680 : Int) = (-522262851022010100004748106574546263210743390478519900382580058904868006553544430780692242176421514678966900845801045976393078691971627035273361106043219 : Int) * 14693262756803837855544341905453491148579354899642098386369938049082823979264761029261379246971686700935139851920990167495928162005 * 29145431636933936906001460006131383398717696505565246896960119069959352386540478864297014382155152516702426206610754776239474067055524028572089949618176 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082E0LogY) * q11EdgeS001G020082E0LogP6) / ((1 : Rat) - (q11EdgeS001G020082E0LogY ^ 2))))) = N3.frac (-522262851022010100004748106574546263210743390478519900382580058904868006553544430780692242176421514678966900845801045976393078691971627035273361106043219) (1602998740031366529830080300337226086929473307806088579332806548847764381259726337536335791018533388418633441363591512693171073688053821571464947228999680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G020082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1602998740031366529830080300337226086929473307806088579332806548847764381259726337536335791018533388418633441363591512693171073688053821571464947228999680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (152873872759949353201873807939264877980182009487732751782684950718666494489643701318391398527005518762458175789221907872502429360204107434412474368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-522262851022010100004748106574546263210743390478519900382580058904868006553544430780692242176421514678966900845801045976393078691971627035273361106043219 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1602998740031366529830080300337226086929473307806088579332806548847764381259726337536335791018533388418633441363591512693171073688053821571464947228999680) * (152873872759949353201873807939264877980182009487732751782684950718666494489643701318391398527005518762458175789221907872502429360204107434412474368000000000000000000000 : Int) = (268085414911236690667662052056835488599863768402318112258015786793352825852491769638442299079309358694319417041555102259363503854893376428002657145022998371223698398493 : Int) * 1602998740031366529830080300337226086929473307806088579332806548847764381259726337536335791018533388418633441363591512693171073688053821571464947228999680 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082E0LogY) * q11EdgeS001G020082E0LogP6) / ((1 : Rat) - (q11EdgeS001G020082E0LogY ^ 2))))) + ((q11EdgeS001G020082E0LogK : Rat) * L2.lo)) = N3.frac (268085414911236690667662052056835488599863768402318112258015786793352825852491769638442299079309358694319417041555102259363503854893376428002657145022998371223698398493) (152873872759949353201873807939264877980182009487732751782684950718666494489643701318391398527005518762458175789221907872502429360204107434412474368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (14693262756803837855544341905453491148579354899642098386369938049082823979264761029261379246971686700935139851920990167495928162005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (29145431636933936906001460006131383398717696505565246896960119069959352386540478864297014382155152516702426206610754776239474067055524028572089949618176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1602998740031366529830080300337226086929473307806088579332806548847764381259726337536335791018533388418633441363591512693171073688053821571464947228999680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4787118731970594011756799327861624859443350960281852719021076650640892615853024731869987402052254468179969964619951777472112231944 : Int) * 29145431636933936906001460006131383398717696505565246896960119069959352386540478864297014382155152516702426206610754776239474067055524028572089949618176 + (3037232418041830562400796474373941413849789849359438780923136039288035351305843849457664809571777594693816890759216425477554415349788818203077 : Int) * 14693262756803837855544341905453491148579354899642098386369938049082823979264761029261379246971686700935139851920990167495928162005) * (1602998740031366529830080300337226086929473307806088579332806548847764381259726337536335791018533388418633441363591512693171073688053821571464947228999680 : Int) = (-522262850687914534020146744710458651029609834955043016953041793003323042231860542137049418736078385626071365429481187992879271889440641346796591103704749 : Int) * 14693262756803837855544341905453491148579354899642098386369938049082823979264761029261379246971686700935139851920990167495928162005 * 29145431636933936906001460006131383398717696505565246896960119069959352386540478864297014382155152516702426206610754776239474067055524028572089949618176 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082E0LogY) * q11EdgeS001G020082E0LogP6) / ((1 : Rat) - (q11EdgeS001G020082E0LogY ^ 2))))) = N3.frac (-522262850687914534020146744710458651029609834955043016953041793003323042231860542137049418736078385626071365429481187992879271889440641346796591103704749) (1602998740031366529830080300337226086929473307806088579332806548847764381259726337536335791018533388418633441363591512693171073688053821571464947228999680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1602998740031366529830080300337226086929473307806088579332806548847764381259726337536335791018533388418633441363591512693171073688053821571464947228999680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (793789036588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1602998740031366529830080300337226086929473307806088579332806548847764381259726337536335791018533388418633441363591512693171073688053821571464947228999680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-522262850687914534020146744710458651029609834955043016953041793003323042231860542137049418736078385626071365429481187992879271889440641346796591103704749 : Int) * 793789036588 + (1 : Int) * 1602998740031366529830080300337226086929473307806088579332806548847764381259726337536335791018533388418633441363591512693171073688053821571464947228999680) * (1602998740031366529830080300337226086929473307806088579332806548847764381259726337536335791018533388418633441363591512693171073688053821571464947228999680 : Int) = (-522262850685895107363762511587999459965233352762013455156090107413746298037353125439888883352208532093220277384090002127881289951989998989389331430473389 : Int) * 1602998740031366529830080300337226086929473307806088579332806548847764381259726337536335791018533388418633441363591512693171073688053821571464947228999680 * 793789036588 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082E0LogY) * q11EdgeS001G020082E0LogP6) / ((1 : Rat) - (q11EdgeS001G020082E0LogY ^ 2))))) + ((q11EdgeS001G020082E0LogUp - q11EdgeS001G020082E0LogDown) / q11EdgeS001G020082E0LogDown)) = N3.frac (-522262850685895107363762511587999459965233352762013455156090107413746298037353125439888883352208532093220277384090002127881289951989998989389331430473389) (1602998740031366529830080300337226086929473307806088579332806548847764381259726337536335791018533388418633441363591512693171073688053821571464947228999680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G020082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1602998740031366529830080300337226086929473307806088579332806548847764381259726337536335791018533388418633441363591512693171073688053821571464947228999680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (152873872759949353201873807939264877980182009487732751782684950718666494489643701318391398527005518762458175789221907872502429360204107434412474368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-522262850685895107363762511587999459965233352762013455156090107413746298037353125439888883352208532093220277384090002127881289951989998989389331430473389 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1602998740031366529830080300337226086929473307806088579332806548847764381259726337536335791018533388418633441363591512693171073688053821571464947228999680) * (152873872759949353201873807939264877980182009487732751782684950718666494489643701318391398527005518762458175789221907872502429360204107434412474368000000000000000000000 : Int) = (268085414943291114252199042337620181634512690237027100780285834116059045931359655703672349353966814291086425902597758586970438313060681667104404934084925352645588165347 : Int) * 1602998740031366529830080300337226086929473307806088579332806548847764381259726337536335791018533388418633441363591512693171073688053821571464947228999680 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082E0LogY) * q11EdgeS001G020082E0LogP6) / ((1 : Rat) - (q11EdgeS001G020082E0LogY ^ 2))))) + ((q11EdgeS001G020082E0LogUp - q11EdgeS001G020082E0LogDown) / q11EdgeS001G020082E0LogDown)) + ((q11EdgeS001G020082E0LogK : Rat) * L2.hi)) = N3.frac (268085414943291114252199042337620181634512690237027100780285834116059045931359655703672349353966814291086425902597758586970438313060681667104404934084925352645588165347) (152873872759949353201873807939264877980182009487732751782684950718666494489643701318391398527005518762458175789221907872502429360204107434412474368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (152873872759949353201873807939264877980182009487732751782684950718666494489643701318391398527005518762458175789221907872502429360204107434412474368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1928145245557 : Int) * 152873872759949353201873807939264877980182009487732751782684950718666494489643701318391398527005518762458175789221907872502429360204107434412474368000000000000000000000 ≤ (268085414911236690667662052056835488599863768402318112258015786793352825852491769638442299079309358694319417041555102259363503854893376428002657145022998371223698398493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76077364906193499695102642716820264600091995362032836853077248440238628818359492653555029727710125792096890800673354370872086508660363666145453124365343153922735341568 rfl
  have hInt115 : (268085414911236690667662052056835488599863768402318112258015786793352825852491769638442299079309358694319417041555102259363503854893376428002657145022998371223698398493 : Int) * 1099511627776 < ((1928145245557 : Int)+1) * 152873872759949353201873807939264877980182009487732751782684950718666494489643701318391398527005518762458175789221907872502429360204107434412474368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76796507853755853506771165222444613380090014125699914929607702278427865671284208664836368799295392970361284988548553501630342851543743768267021243634656846077264658431 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082E0LogY) * q11EdgeS001G020082E0LogP6) / ((1 : Rat) - (q11EdgeS001G020082E0LogY ^ 2))))) + ((q11EdgeS001G020082E0LogK : Rat) * L2.lo))) = N3.frac (1928145245557) 1099511627776 := root129_rdn_cert (1928145245557 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (152873872759949353201873807939264877980182009487732751782684950718666494489643701318391398527005518762458175789221907872502429360204107434412474368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1928145245789 : Int)-1) * 152873872759949353201873807939264877980182009487732751782684950718666494489643701318391398527005518762458175789221907872502429360204107434412474368000000000000000000000 < (268085414943291114252199042337620181634512690237027100780285834116059045931359655703672349353966814291086425902597758586970438313060681667104404934084925352645588165347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6424210213563836971722141857958666342316189075407733490120436784402908543864781504076854005170687483885134828459468627689265489727141954952297526801471705601405878271 rfl
  have hInt119 : (268085414943291114252199042337620181634512690237027100780285834116059045931359655703672349353966814291086425902597758586970438313060681667104404934084925352645588165347 : Int) * 1099511627776 ≤ (1928145245789 : Int) * 152873872759949353201873807939264877980182009487732751782684950718666494489643701318391398527005518762458175789221907872502429360204107434412474368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146449662546385516230151666081306211637865820412325018292564513934263585945778919814314544521834831278573040960762439244813163870476965479460176841198528294398594121728 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082E0LogY) * q11EdgeS001G020082E0LogP6) / ((1 : Rat) - (q11EdgeS001G020082E0LogY ^ 2))))) + ((q11EdgeS001G020082E0LogUp - q11EdgeS001G020082E0LogDown) / q11EdgeS001G020082E0LogDown)) + ((q11EdgeS001G020082E0LogK : Rat) * L2.hi))) = N3.frac (1928145245789) 1099511627776 := root129_rup_cert (1928145245789 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G020082E0LogPositive.lo = N3.frac (1928145245557) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G020082E0LogPositive.hi = N3.frac (1928145245789) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1928145245557 : Int) * 1099511627776 = (1928145245557 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082E0LogY) * q11EdgeS001G020082E0LogP6) / ((1 : Rat) - (q11EdgeS001G020082E0LogY ^ 2))))) + ((q11EdgeS001G020082E0LogK : Rat) * L2.lo))) = q11EdgeS001G020082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1928145245789 : Int) * 1099511627776 = (1928145245789 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G020082E0LogY * q11EdgeS001G020082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082E0LogY) * q11EdgeS001G020082E0LogP6) / ((1 : Rat) - (q11EdgeS001G020082E0LogY ^ 2))))) + ((q11EdgeS001G020082E0LogUp - q11EdgeS001G020082E0LogDown) / q11EdgeS001G020082E0LogDown)) + ((q11EdgeS001G020082E0LogK : Rat) * L2.hi))) = q11EdgeS001G020082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G020082E0LogValue : QI := ⟨((1928145245557 : Rat) / 1099511627776), ((1928145245789 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G020082E0LogValue_exact : logI q11EdgeS001G020082E0LogArgument = q11EdgeS001G020082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G020082E0LogArgument q11EdgeS001G020082E0LogK q11EdgeS001G020082E0LogPositive q11EdgeS001G020082E0LogValue q11EdgeS001G020082E0LogK_exact q11EdgeS001G020082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082E0LogArgument = N3.frac (145012757044356624334606305853973930473924081) (25107932523135541619802086076706002025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25107932523135541619802086076706002025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25107932523135541619802086076706002024999999 rfl
  have hInt7 : (0 : Int) * 25107932523135541619802086076706002025000000 < (145012757044356624334606305853973930473924081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145012757044356624334606305853973930473924080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G020082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G020082E0LogPositive.lo = N3.frac (1928145245557) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G020082E0LogPositive.hi = N3.frac (1928145245789) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G020082E0LogValue.lo = N3.frac (1928145245557) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G020082E0LogValue.hi = N3.frac (1928145245789) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1928145245557 : Int) * 1099511627776 = (1928145245557 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G020082E0LogPositive.lo = q11EdgeS001G020082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1928145245789 : Int) * 1099511627776 = (1928145245789 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G020082E0LogPositive.hi = q11EdgeS001G020082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G020082E0AtanMagnitude : Rat := ((12030380599479897313241 : Rat) / 531695096850000000000)
def q11EdgeS001G020082E0AtanReduced : Rat := ((531695096850000000000 : Rat) / 12030380599479897313241)
def q11EdgeS001G020082E0AtanRatio : Rat := ((531695096850000000000 : Rat) / 12030380599479897313241)
def q11EdgeS001G020082E0AtanDown : Rat := ((24297026041 : Rat) / 549755813888)
def q11EdgeS001G020082E0AtanUp : Rat := ((48594052083 : Rat) / 1099511627776)
def q11EdgeS001G020082E0AtanIndex : Nat := 0
theorem q11EdgeS001G020082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G020082E0AtanArgument = q11EdgeS001G020082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G020082E0AtanArgument = N3.frac (12030380599479897313241) (531695096850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (531695096850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531695096849999999999 rfl
  have hInt5 : (0 : Int) * 531695096850000000000 ≤ (12030380599479897313241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12030380599479897313241 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G020082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G020082E0AtanMagnitude = N3.frac (12030380599479897313241) (531695096850000000000) := rfl
  have hInt8 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12030380599479897313241 : Int) * 531695096850000000000 = (12030380599479897313241 : Int) * 531695096850000000000 := rfl
  have hBridge11 : q11EdgeS001G020082E0AtanArgument = q11EdgeS001G020082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G020082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G020082E0AtanMagnitude = q11EdgeS001G020082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G020082E0AtanMagnitude = N3.frac (12030380599479897313241) (531695096850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (531695096850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531695096849999999999 rfl
  have hInt5 : (1 : Int) * 531695096850000000000 < (12030380599479897313241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11498685502629897313240 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G020082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12030380599479897313241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12030380599479897313241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 531695096850000000000 * (12030380599479897313241 : Int) = (531695096850000000000 : Int) * 1 * (12030380599479897313241 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G020082E0AtanMagnitude) = N3.frac (531695096850000000000) (12030380599479897313241) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G020082E0AtanReduced = N3.frac (531695096850000000000) (12030380599479897313241) := rfl
  have hInt14 : (12030380599479897313241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12030380599479897313241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (531695096850000000000 : Int) * 12030380599479897313241 = (531695096850000000000 : Int) * 12030380599479897313241 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G020082E0AtanMagnitude) = q11EdgeS001G020082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G020082E0AtanIndex_exact : atIdx q11EdgeS001G020082E0AtanReduced = q11EdgeS001G020082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G020082E0AtanReduced = N3.frac (531695096850000000000) (12030380599479897313241) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12030380599479897313241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12030380599479897313240 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (531695096850000000000 : Int) * 8 < (1 : Int) * 12030380599479897313241 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7776819824679897313240 rfl
  have hBridge13 : q11EdgeS001G020082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G020082E0AtanIndex]
theorem q11EdgeS001G020082E0AtanRatio_exact : (q11EdgeS001G020082E0AtanReduced - (q11EdgeS001G020082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G020082E0AtanReduced * ((q11EdgeS001G020082E0AtanIndex : Rat) / 4)) = q11EdgeS001G020082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G020082E0AtanReduced = N3.frac (531695096850000000000) (12030380599479897313241) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G020082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G020082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G020082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G020082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12030380599479897313241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12030380599479897313241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((531695096850000000000 : Int) * 1 - (0 : Int) * 12030380599479897313241) * (12030380599479897313241 : Int) = (531695096850000000000 : Int) * 12030380599479897313241 * 1 := rfl
  have hBridge16 : (q11EdgeS001G020082E0AtanReduced - ((q11EdgeS001G020082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (531695096850000000000) (12030380599479897313241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12030380599479897313241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (531695096850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12030380599479897313241 * 1 := rfl
  have hBridge22 : (q11EdgeS001G020082E0AtanReduced * ((q11EdgeS001G020082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G020082E0AtanReduced * ((q11EdgeS001G020082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12030380599479897313241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12030380599479897313241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (531695096850000000000 : Int) * 1 * (12030380599479897313241 : Int) = (531695096850000000000 : Int) * 12030380599479897313241 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G020082E0AtanReduced - ((q11EdgeS001G020082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G020082E0AtanReduced * ((q11EdgeS001G020082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (531695096850000000000) (12030380599479897313241) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G020082E0AtanRatio = N3.frac (531695096850000000000) (12030380599479897313241) := rfl
  have hInt35 : (12030380599479897313241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12030380599479897313241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (531695096850000000000 : Int) * 12030380599479897313241 = (531695096850000000000 : Int) * 12030380599479897313241 := rfl
  have hBridge38 : ((q11EdgeS001G020082E0AtanReduced - ((q11EdgeS001G020082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G020082E0AtanReduced * ((q11EdgeS001G020082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G020082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G020082E0AtanDown_exact : rdn q11EdgeS001G020082E0AtanRatio = q11EdgeS001G020082E0AtanDown := by
  have hBridge1 : q11EdgeS001G020082E0AtanRatio = N3.frac (531695096850000000000) (12030380599479897313241) := rfl
  have hInt2 : 0 < (12030380599479897313241 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (48594052082 : Int) * 12030380599479897313241 ≤ (531695096850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 652957953954977782238 rfl
  have hInt4 : (531695096850000000000 : Int) * 1099511627776 < ((48594052082 : Int)+1) * 12030380599479897313241 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11377422645524919531002 rfl
  have hBridge5 : (rdn q11EdgeS001G020082E0AtanRatio) = N3.frac (48594052082) 1099511627776 := root129_rdn_cert (48594052082 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G020082E0AtanDown = N3.frac (24297026041) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48594052082 : Int) * 549755813888 = (24297026041 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G020082E0AtanRatio) = q11EdgeS001G020082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G020082E0AtanUp_exact : rup q11EdgeS001G020082E0AtanRatio = q11EdgeS001G020082E0AtanUp := by
  have hBridge1 : q11EdgeS001G020082E0AtanRatio = N3.frac (531695096850000000000) (12030380599479897313241) := rfl
  have hInt2 : 0 < (12030380599479897313241 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((48594052083 : Int)-1) * 12030380599479897313241 < (531695096850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 652957953954977782237 rfl
  have hInt4 : (531695096850000000000 : Int) * 1099511627776 ≤ (48594052083 : Int) * 12030380599479897313241 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11377422645524919531003 rfl
  have hBridge5 : (rup q11EdgeS001G020082E0AtanRatio) = N3.frac (48594052083) 1099511627776 := root129_rup_cert (48594052083 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G020082E0AtanUp = N3.frac (48594052083) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48594052083 : Int) * 1099511627776 = (48594052083 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G020082E0AtanRatio) = q11EdgeS001G020082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G020082E0AtanH0 : Rat := ((8732106409093672163761926020250930103154242235625505491605855361640643263412930410086287328828474018220358127560513363317 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G020082E0AtanH1 : Rat := ((9625694216063065254680025420179213705513230840466536397928241532383746486493814155782580295847803 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G020082E0AtanH2 : Rat := ((19104988767778351969723419984304332440368562600179217889745785957460410517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G020082E0AtanH3 : Rat := ((9029324922159163826695831635779951041360302982879 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G020082E0AtanH4 : Rat := ((3319232894670296941238855 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G020082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G020082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G020082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G020082E0AtanP1 : Rat := ((590345474437032133681 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G020082E0AtanP2 : Rat := ((348507779188284560413279705457767454609761 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G020082E0AtanP3 : Rat := ((205739990249904282407142051288650891816636174094538169039460241 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G020082E0AtanP4 : Rat := ((121457672154750108974697940199743402977953038151934665589316874900909597408796477121 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G020082E0AtanP5 : Rat := ((71701987092213460047937530458620681957362300589702579839713163810184542430608604858783933548466730012401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G020082E0AtanP6 : Rat := ((42328943588030709189257313486841651356051218247419794707966914718103138687658771200651060779087059876049426866434568619778081 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G020082E0AtanH6_exact : hsum (-q11EdgeS001G020082E0AtanDown ^ 2) 6 0 = q11EdgeS001G020082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G020082E0AtanDown = N3.frac (24297026041) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24297026041 : Int) * (24297026041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (590345474437032133681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanDown) = N3.frac (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082E0AtanDown ^ 2) = (q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanDown) := pow_two q11EdgeS001G020082E0AtanDown
  have hBridge8 : (q11EdgeS001G020082E0AtanDown ^ 2) = N3.frac (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082E0AtanDown ^ 2)) = N3.frac (-590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G020082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G020082E0AtanH5_exact : hsum (-q11EdgeS001G020082E0AtanDown ^ 2) 5 1 = q11EdgeS001G020082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G020082E0AtanDown = N3.frac (24297026041) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24297026041 : Int) * (24297026041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (590345474437032133681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanDown) = N3.frac (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082E0AtanDown ^ 2) = (q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanDown) := pow_two q11EdgeS001G020082E0AtanDown
  have hBridge8 : (q11EdgeS001G020082E0AtanDown ^ 2) = N3.frac (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082E0AtanDown ^ 2)) = N3.frac (-590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-590345474437032133681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G020082E0AtanDown ^ 2)) * q11EdgeS001G020082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G020082E0AtanDown ^ 2)) * q11EdgeS001G020082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G020082E0AtanDown ^ 2)) * q11EdgeS001G020082E0AtanH6)) = q11EdgeS001G020082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082E0AtanDown ^ 2) 5 0 q11EdgeS001G020082E0AtanH6 q11EdgeS001G020082E0AtanH5 q11EdgeS001G020082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3d0b81eb14232bed : q11EdgeS001G020082E0AtanH4 = N3.frac (3319232894670296941238855) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G020082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082E0AtanH4_exact : hsum (-q11EdgeS001G020082E0AtanDown ^ 2) 4 2 = q11EdgeS001G020082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G020082E0AtanDown = N3.frac (24297026041) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24297026041 : Int) * (24297026041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (590345474437032133681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanDown) = N3.frac (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082E0AtanDown ^ 2) = (q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanDown) := pow_two q11EdgeS001G020082E0AtanDown
  have hBridge8 : (q11EdgeS001G020082E0AtanDown ^ 2) = N3.frac (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082E0AtanDown ^ 2)) = N3.frac (-590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082E0AtanH4 = N3.frac (3319232894670296941238855) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3d0b81eb14232bed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-590345474437032133681 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-590345474437032133681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G020082E0AtanDown ^ 2)) * q11EdgeS001G020082E0AtanH5) = N3.frac (-590345474437032133681) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-590345474437032133681 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3319232894670296941238855 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G020082E0AtanDown ^ 2)) * q11EdgeS001G020082E0AtanH5)) = N3.frac (3319232894670296941238855) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3319232894670296941238855 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3319232894670296941238855 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G020082E0AtanDown ^ 2)) * q11EdgeS001G020082E0AtanH5)) = q11EdgeS001G020082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082E0AtanDown ^ 2) 4 1 q11EdgeS001G020082E0AtanH5 q11EdgeS001G020082E0AtanH4 q11EdgeS001G020082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b2cf53fd1cec568e : q11EdgeS001G020082E0AtanH3 = N3.frac (9029324922159163826695831635779951041360302982879) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G020082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082E0AtanH3_exact : hsum (-q11EdgeS001G020082E0AtanDown ^ 2) 3 3 = q11EdgeS001G020082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G020082E0AtanDown = N3.frac (24297026041) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24297026041 : Int) * (24297026041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (590345474437032133681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanDown) = N3.frac (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082E0AtanDown ^ 2) = (q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanDown) := pow_two q11EdgeS001G020082E0AtanDown
  have hBridge8 : (q11EdgeS001G020082E0AtanDown ^ 2) = N3.frac (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082E0AtanDown ^ 2)) = N3.frac (-590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082E0AtanH3 = N3.frac (9029324922159163826695831635779951041360302982879) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b2cf53fd1cec568e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082E0AtanH4 = N3.frac (3319232894670296941238855) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3d0b81eb14232bed
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-590345474437032133681 : Int) * (3319232894670296941238855 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1959494117971139955638323807435734680111375255 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082E0AtanDown ^ 2)) * q11EdgeS001G020082E0AtanH4) = N3.frac (-1959494117971139955638323807435734680111375255) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1959494117971139955638323807435734680111375255 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9029324922159163826695831635779951041360302982879 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G020082E0AtanDown ^ 2)) * q11EdgeS001G020082E0AtanH4)) = N3.frac (9029324922159163826695831635779951041360302982879) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9029324922159163826695831635779951041360302982879 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9029324922159163826695831635779951041360302982879 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G020082E0AtanDown ^ 2)) * q11EdgeS001G020082E0AtanH4)) = q11EdgeS001G020082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082E0AtanDown ^ 2) 3 2 q11EdgeS001G020082E0AtanH4 q11EdgeS001G020082E0AtanH3 q11EdgeS001G020082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d85e64d6238aa862 : q11EdgeS001G020082E0AtanH2 = N3.frac (19104988767778351969723419984304332440368562600179217889745785957460410517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G020082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082E0AtanH2_exact : hsum (-q11EdgeS001G020082E0AtanDown ^ 2) 2 4 = q11EdgeS001G020082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G020082E0AtanDown = N3.frac (24297026041) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24297026041 : Int) * (24297026041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (590345474437032133681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanDown) = N3.frac (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082E0AtanDown ^ 2) = (q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanDown) := pow_two q11EdgeS001G020082E0AtanDown
  have hBridge8 : (q11EdgeS001G020082E0AtanDown ^ 2) = N3.frac (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082E0AtanDown ^ 2)) = N3.frac (-590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082E0AtanH2 = N3.frac (19104988767778351969723419984304332440368562600179217889745785957460410517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d85e64d6238aa862
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082E0AtanH3 = N3.frac (9029324922159163826695831635779951041360302982879) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b2cf53fd1cec568e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-590345474437032133681 : Int) * (9029324922159163826695831635779951041360302982879 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-5330421105018169809144653185516422765182294135418728232946238182247599 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082E0AtanDown ^ 2)) * q11EdgeS001G020082E0AtanH3) = N3.frac (-5330421105018169809144653185516422765182294135418728232946238182247599) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-5330421105018169809144653185516422765182294135418728232946238182247599 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19104988767778351969723419984304332440368562600179217889745785957460410517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G020082E0AtanDown ^ 2)) * q11EdgeS001G020082E0AtanH3)) = N3.frac (19104988767778351969723419984304332440368562600179217889745785957460410517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19104988767778351969723419984304332440368562600179217889745785957460410517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19104988767778351969723419984304332440368562600179217889745785957460410517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G020082E0AtanDown ^ 2)) * q11EdgeS001G020082E0AtanH3)) = q11EdgeS001G020082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082E0AtanDown ^ 2) 2 3 q11EdgeS001G020082E0AtanH3 q11EdgeS001G020082E0AtanH2 q11EdgeS001G020082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_04c8affc3a956908 : q11EdgeS001G020082E0AtanH1 = N3.frac (9625694216063065254680025420179213705513230840466536397928241532383746486493814155782580295847803) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G020082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082E0AtanH1_exact : hsum (-q11EdgeS001G020082E0AtanDown ^ 2) 1 5 = q11EdgeS001G020082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G020082E0AtanDown = N3.frac (24297026041) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24297026041 : Int) * (24297026041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (590345474437032133681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanDown) = N3.frac (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082E0AtanDown ^ 2) = (q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanDown) := pow_two q11EdgeS001G020082E0AtanDown
  have hBridge8 : (q11EdgeS001G020082E0AtanDown ^ 2) = N3.frac (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082E0AtanDown ^ 2)) = N3.frac (-590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082E0AtanH1 = N3.frac (9625694216063065254680025420179213705513230840466536397928241532383746486493814155782580295847803) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_04c8affc3a956908
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082E0AtanH2 = N3.frac (19104988767778351969723419984304332440368562600179217889745785957460410517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d85e64d6238aa862
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-590345474437032133681 : Int) * (19104988767778351969723419984304332440368562600179217889745785957460410517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-11278543658228281125638918202945249041939953759768091481262596657908916930560200766330682323077 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082E0AtanDown ^ 2)) * q11EdgeS001G020082E0AtanH2) = N3.frac (-11278543658228281125638918202945249041939953759768091481262596657908916930560200766330682323077) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-11278543658228281125638918202945249041939953759768091481262596657908916930560200766330682323077 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9625694216063065254680025420179213705513230840466536397928241532383746486493814155782580295847803 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G020082E0AtanDown ^ 2)) * q11EdgeS001G020082E0AtanH2)) = N3.frac (9625694216063065254680025420179213705513230840466536397928241532383746486493814155782580295847803) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9625694216063065254680025420179213705513230840466536397928241532383746486493814155782580295847803 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9625694216063065254680025420179213705513230840466536397928241532383746486493814155782580295847803 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G020082E0AtanDown ^ 2)) * q11EdgeS001G020082E0AtanH2)) = q11EdgeS001G020082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082E0AtanDown ^ 2) 1 4 q11EdgeS001G020082E0AtanH2 q11EdgeS001G020082E0AtanH1 q11EdgeS001G020082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d7db80a45b33711b : q11EdgeS001G020082E0AtanH0 = N3.frac (8732106409093672163761926020250930103154242235625505491605855361640643263412930410086287328828474018220358127560513363317) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G020082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082E0AtanH0_exact : hsum (-q11EdgeS001G020082E0AtanDown ^ 2) 0 6 = q11EdgeS001G020082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G020082E0AtanDown = N3.frac (24297026041) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24297026041 : Int) * (24297026041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (590345474437032133681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanDown) = N3.frac (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082E0AtanDown ^ 2) = (q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanDown) := pow_two q11EdgeS001G020082E0AtanDown
  have hBridge8 : (q11EdgeS001G020082E0AtanDown ^ 2) = N3.frac (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082E0AtanDown ^ 2)) = N3.frac (-590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082E0AtanH0 = N3.frac (8732106409093672163761926020250930103154242235625505491605855361640643263412930410086287328828474018220358127560513363317) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d7db80a45b33711b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082E0AtanH1 = N3.frac (9625694216063065254680025420179213705513230840466536397928241532383746486493814155782580295847803) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_04c8affc3a956908
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-590345474437032133681 : Int) * (9625694216063065254680025420179213705513230840466536397928241532383746486493814155782580295847803 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-5682485018767546353073912356917694260240744992911961478358183684887996634291015100940355854804874284919695569926152843 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082E0AtanDown ^ 2)) * q11EdgeS001G020082E0AtanH1) = N3.frac (-5682485018767546353073912356917694260240744992911961478358183684887996634291015100940355854804874284919695569926152843) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-5682485018767546353073912356917694260240744992911961478358183684887996634291015100940355854804874284919695569926152843 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8732106409093672163761926020250930103154242235625505491605855361640643263412930410086287328828474018220358127560513363317 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G020082E0AtanDown ^ 2)) * q11EdgeS001G020082E0AtanH1)) = N3.frac (8732106409093672163761926020250930103154242235625505491605855361640643263412930410086287328828474018220358127560513363317) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8732106409093672163761926020250930103154242235625505491605855361640643263412930410086287328828474018220358127560513363317 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8732106409093672163761926020250930103154242235625505491605855361640643263412930410086287328828474018220358127560513363317 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G020082E0AtanDown ^ 2)) * q11EdgeS001G020082E0AtanH1)) = q11EdgeS001G020082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082E0AtanDown ^ 2) 0 5 q11EdgeS001G020082E0AtanH1 q11EdgeS001G020082E0AtanH0 q11EdgeS001G020082E0AtanH1_exact hBridge33
theorem q11EdgeS001G020082E0AtanP0_exact : (q11EdgeS001G020082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G020082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G020082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G020082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5d13e47e794dd6d3 : q11EdgeS001G020082E0AtanP1 = N3.frac (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G020082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082E0AtanP1_exact : (q11EdgeS001G020082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G020082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G020082E0AtanP1 = N3.frac (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5d13e47e794dd6d3
  have hBridge2 : q11EdgeS001G020082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G020082E0AtanDown = N3.frac (24297026041) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24297026041 : Int) * (24297026041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (590345474437032133681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanDown) = N3.frac (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082E0AtanDown ^ 2) = (q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanDown) := pow_two q11EdgeS001G020082E0AtanDown
  have hBridge10 : (q11EdgeS001G020082E0AtanDown ^ 2) = N3.frac (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (590345474437032133681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (590345474437032133681 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082E0AtanP0 * (q11EdgeS001G020082E0AtanDown ^ 2)) = N3.frac (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (590345474437032133681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (590345474437032133681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082E0AtanP0 * (q11EdgeS001G020082E0AtanDown ^ 2)) = q11EdgeS001G020082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082E0AtanDown ^ 2) 0 q11EdgeS001G020082E0AtanP0 q11EdgeS001G020082E0AtanP1 q11EdgeS001G020082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_40702d3e590a5237 : q11EdgeS001G020082E0AtanP2 = N3.frac (348507779188284560413279705457767454609761) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G020082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082E0AtanP2_exact : (q11EdgeS001G020082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G020082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G020082E0AtanP2 = N3.frac (348507779188284560413279705457767454609761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_40702d3e590a5237
  have hBridge2 : q11EdgeS001G020082E0AtanP1 = N3.frac (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5d13e47e794dd6d3
  have hBridge3 : q11EdgeS001G020082E0AtanDown = N3.frac (24297026041) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24297026041 : Int) * (24297026041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (590345474437032133681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanDown) = N3.frac (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082E0AtanDown ^ 2) = (q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanDown) := pow_two q11EdgeS001G020082E0AtanDown
  have hBridge10 : (q11EdgeS001G020082E0AtanDown ^ 2) = N3.frac (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (590345474437032133681 : Int) * (590345474437032133681 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (348507779188284560413279705457767454609761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082E0AtanP1 * (q11EdgeS001G020082E0AtanDown ^ 2)) = N3.frac (348507779188284560413279705457767454609761) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (348507779188284560413279705457767454609761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (348507779188284560413279705457767454609761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082E0AtanP1 * (q11EdgeS001G020082E0AtanDown ^ 2)) = q11EdgeS001G020082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082E0AtanDown ^ 2) 1 q11EdgeS001G020082E0AtanP1 q11EdgeS001G020082E0AtanP2 q11EdgeS001G020082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_81334bca92cb33f4 : q11EdgeS001G020082E0AtanP3 = N3.frac (205739990249904282407142051288650891816636174094538169039460241) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G020082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082E0AtanP3_exact : (q11EdgeS001G020082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G020082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G020082E0AtanP3 = N3.frac (205739990249904282407142051288650891816636174094538169039460241) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_81334bca92cb33f4
  have hBridge2 : q11EdgeS001G020082E0AtanP2 = N3.frac (348507779188284560413279705457767454609761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_40702d3e590a5237
  have hBridge3 : q11EdgeS001G020082E0AtanDown = N3.frac (24297026041) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24297026041 : Int) * (24297026041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (590345474437032133681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanDown) = N3.frac (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082E0AtanDown ^ 2) = (q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanDown) := pow_two q11EdgeS001G020082E0AtanDown
  have hBridge10 : (q11EdgeS001G020082E0AtanDown ^ 2) = N3.frac (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (348507779188284560413279705457767454609761 : Int) * (590345474437032133681 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (205739990249904282407142051288650891816636174094538169039460241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082E0AtanP2 * (q11EdgeS001G020082E0AtanDown ^ 2)) = N3.frac (205739990249904282407142051288650891816636174094538169039460241) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (205739990249904282407142051288650891816636174094538169039460241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (205739990249904282407142051288650891816636174094538169039460241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082E0AtanP2 * (q11EdgeS001G020082E0AtanDown ^ 2)) = q11EdgeS001G020082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082E0AtanDown ^ 2) 2 q11EdgeS001G020082E0AtanP2 q11EdgeS001G020082E0AtanP3 q11EdgeS001G020082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f0672405d0892241 : q11EdgeS001G020082E0AtanP4 = N3.frac (121457672154750108974697940199743402977953038151934665589316874900909597408796477121) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G020082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082E0AtanP4_exact : (q11EdgeS001G020082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G020082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G020082E0AtanP4 = N3.frac (121457672154750108974697940199743402977953038151934665589316874900909597408796477121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f0672405d0892241
  have hBridge2 : q11EdgeS001G020082E0AtanP3 = N3.frac (205739990249904282407142051288650891816636174094538169039460241) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_81334bca92cb33f4
  have hBridge3 : q11EdgeS001G020082E0AtanDown = N3.frac (24297026041) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24297026041 : Int) * (24297026041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (590345474437032133681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanDown) = N3.frac (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082E0AtanDown ^ 2) = (q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanDown) := pow_two q11EdgeS001G020082E0AtanDown
  have hBridge10 : (q11EdgeS001G020082E0AtanDown ^ 2) = N3.frac (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (205739990249904282407142051288650891816636174094538169039460241 : Int) * (590345474437032133681 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (121457672154750108974697940199743402977953038151934665589316874900909597408796477121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082E0AtanP3 * (q11EdgeS001G020082E0AtanDown ^ 2)) = N3.frac (121457672154750108974697940199743402977953038151934665589316874900909597408796477121) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (121457672154750108974697940199743402977953038151934665589316874900909597408796477121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (121457672154750108974697940199743402977953038151934665589316874900909597408796477121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082E0AtanP3 * (q11EdgeS001G020082E0AtanDown ^ 2)) = q11EdgeS001G020082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082E0AtanDown ^ 2) 3 q11EdgeS001G020082E0AtanP3 q11EdgeS001G020082E0AtanP4 q11EdgeS001G020082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b01746fd0691bfa7 : q11EdgeS001G020082E0AtanP5 = N3.frac (71701987092213460047937530458620681957362300589702579839713163810184542430608604858783933548466730012401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G020082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082E0AtanP5_exact : (q11EdgeS001G020082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G020082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G020082E0AtanP5 = N3.frac (71701987092213460047937530458620681957362300589702579839713163810184542430608604858783933548466730012401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b01746fd0691bfa7
  have hBridge2 : q11EdgeS001G020082E0AtanP4 = N3.frac (121457672154750108974697940199743402977953038151934665589316874900909597408796477121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f0672405d0892241
  have hBridge3 : q11EdgeS001G020082E0AtanDown = N3.frac (24297026041) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24297026041 : Int) * (24297026041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (590345474437032133681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanDown) = N3.frac (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082E0AtanDown ^ 2) = (q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanDown) := pow_two q11EdgeS001G020082E0AtanDown
  have hBridge10 : (q11EdgeS001G020082E0AtanDown ^ 2) = N3.frac (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (121457672154750108974697940199743402977953038151934665589316874900909597408796477121 : Int) * (590345474437032133681 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (71701987092213460047937530458620681957362300589702579839713163810184542430608604858783933548466730012401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082E0AtanP4 * (q11EdgeS001G020082E0AtanDown ^ 2)) = N3.frac (71701987092213460047937530458620681957362300589702579839713163810184542430608604858783933548466730012401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71701987092213460047937530458620681957362300589702579839713163810184542430608604858783933548466730012401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (71701987092213460047937530458620681957362300589702579839713163810184542430608604858783933548466730012401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082E0AtanP4 * (q11EdgeS001G020082E0AtanDown ^ 2)) = q11EdgeS001G020082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082E0AtanDown ^ 2) 4 q11EdgeS001G020082E0AtanP4 q11EdgeS001G020082E0AtanP5 q11EdgeS001G020082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d940336bc973e988 : q11EdgeS001G020082E0AtanP6 = N3.frac (42328943588030709189257313486841651356051218247419794707966914718103138687658771200651060779087059876049426866434568619778081) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G020082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082E0AtanP6_exact : (q11EdgeS001G020082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G020082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G020082E0AtanP6 = N3.frac (42328943588030709189257313486841651356051218247419794707966914718103138687658771200651060779087059876049426866434568619778081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d940336bc973e988
  have hBridge2 : q11EdgeS001G020082E0AtanP5 = N3.frac (71701987092213460047937530458620681957362300589702579839713163810184542430608604858783933548466730012401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b01746fd0691bfa7
  have hBridge3 : q11EdgeS001G020082E0AtanDown = N3.frac (24297026041) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24297026041 : Int) * (24297026041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (590345474437032133681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanDown) = N3.frac (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082E0AtanDown ^ 2) = (q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanDown) := pow_two q11EdgeS001G020082E0AtanDown
  have hBridge10 : (q11EdgeS001G020082E0AtanDown ^ 2) = N3.frac (590345474437032133681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71701987092213460047937530458620681957362300589702579839713163810184542430608604858783933548466730012401 : Int) * (590345474437032133681 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (42328943588030709189257313486841651356051218247419794707966914718103138687658771200651060779087059876049426866434568619778081 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082E0AtanP5 * (q11EdgeS001G020082E0AtanDown ^ 2)) = N3.frac (42328943588030709189257313486841651356051218247419794707966914718103138687658771200651060779087059876049426866434568619778081) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42328943588030709189257313486841651356051218247419794707966914718103138687658771200651060779087059876049426866434568619778081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (42328943588030709189257313486841651356051218247419794707966914718103138687658771200651060779087059876049426866434568619778081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082E0AtanP5 * (q11EdgeS001G020082E0AtanDown ^ 2)) = q11EdgeS001G020082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082E0AtanDown ^ 2) 5 q11EdgeS001G020082E0AtanP5 q11EdgeS001G020082E0AtanP6 q11EdgeS001G020082E0AtanP5_exact hBridge19
def q11EdgeS001G020082E0AtanSeries : QI := ⟨((833595099042562763670103148891639615734450517529928821084373053528776832684052258813447158319653397622915662326547816163212648558030084210927907220967183519 : Rat) / (45045 * 2 ^ 507)), ((833595099059728196023088579117205316293671239013892080568928092422997730713661366478028393149346931174233348506533647513189334480872383551314357063014099809 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G020082E0AtanShifted : QI := ⟨((833595099042562763670103148891639615734450517529928821084373053528776832684052258813447158319653397622915662326547816163212648558030084210927907220967183519 : Rat) / (45045 * 2 ^ 507)), ((833595099059728196023088579117205316293671239013892080568928092422997730713661366478028393149346931174233348506533647513189334480872383551314357063014099809 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G020082E0AtanPositive : QI := ⟨((549563642756837995039793229380617231532592826134089926024006524767264408619742522217960113905077149939131030822195402399671632028724378558536118909256229947941984124319971 : Rat) / (859165191650390625 * 2 ^ 507)), ((549563642757165399680894176825198873593854136036583722371128300758917606942661700567591443571586484796292295299307807358695072732349464448647984377997779193952875036493597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G020082E0AtanValue : QI := ⟨((1678546376481 : Rat) / 1099511627776), ((1678546376483 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9ecedc5cabd823e3 : q11EdgeS001G020082E0AtanSeries.lo = N3.frac (833595099042562763670103148891639615734450517529928821084373053528776832684052258813447158319653397622915662326547816163212648558030084210927907220967183519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_be9cd21d357627e8 : q11EdgeS001G020082E0AtanSeries.hi = N3.frac (833595099059728196023088579117205316293671239013892080568928092422997730713661366478028393149346931174233348506533647513189334480872383551314357063014099809) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082E0AtanSeries_exact : atser q11EdgeS001G020082E0AtanRatio = q11EdgeS001G020082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G020082E0AtanRatio q11EdgeS001G020082E0AtanDown q11EdgeS001G020082E0AtanUp q11EdgeS001G020082E0AtanH0 q11EdgeS001G020082E0AtanP6 q11EdgeS001G020082E0AtanSeries
    q11EdgeS001G020082E0AtanDown_exact q11EdgeS001G020082E0AtanUp_exact q11EdgeS001G020082E0AtanH0_exact q11EdgeS001G020082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082E0AtanDown = N3.frac (24297026041) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G020082E0AtanUp = N3.frac (48594052083) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G020082E0AtanH0 = N3.frac (8732106409093672163761926020250930103154242235625505491605855361640643263412930410086287328828474018220358127560513363317) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d7db80a45b33711b
  have hBridge7 : q11EdgeS001G020082E0AtanP6 = N3.frac (42328943588030709189257313486841651356051218247419794707966914718103138687658771200651060779087059876049426866434568619778081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d940336bc973e988
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (24297026041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24297026041 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G020082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (24297026041 : Int) * (8732106409093672163761926020250930103154242235625505491605855361640643263412930410086287328828474018220358127560513363317 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (212164216814531951771240333038352342070809439838614964853335974629862181855135192709987332285553763242991949901683792991841643137997 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanH0) = N3.frac (212164216814531951771240333038352342070809439838614964853335974629862181855135192709987332285553763242991949901683792991841643137997) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24297026041 : Int) * (42328943588030709189257313486841651356051218247419794707966914718103138687658771200651060779087059876049426866434568619778081 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1028467444646402117079082943239492113841419412687333133078346117072178134817879729184279659903752042014499156776885742577349461698007321 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanP6) = N3.frac (1028467444646402117079082943239492113841419412687333133078346117072178134817879729184279659903752042014499156776885742577349461698007321) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1028467444646402117079082943239492113841419412687333133078346117072178134817879729184279659903752042014499156776885742577349461698007321 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1028467444646402117079082943239492113841419412687333133078346117072178134817879729184279659903752042014499156776885742577349461698007321 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanP6) / (13 : Rat)) = N3.frac (1028467444646402117079082943239492113841419412687333133078346117072178134817879729184279659903752042014499156776885742577349461698007321) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((212164216814531951771240333038352342070809439838614964853335974629862181855135192709987332285553763242991949901683792991841643137997 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1028467444646402117079082943239492113841419412687333133078346117072178134817879729184279659903752042014499156776885742577349461698007321 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (833595099042562763670103148891639615734450517529928821084373053528776832684052258813447158319653397622915662326547816163212648558030084210927907220967183519 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanH0) - ((q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanP6) / (13 : Rat))) = N3.frac (833595099042562763670103148891639615734450517529928821084373053528776832684052258813447158319653397622915662326547816163212648558030084210927907220967183519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((212164216814531951771240333038352342070809439838614964853335974629862181855135192709987332285553763242991949901683792991841643137997 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1028467444646402117079082943239492113841419412687333133078346117072178134817879729184279659903752042014499156776885742577349461698007321 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (833595099042562770797382540291206287092495314179609170005409583451995444916990850123641632607559920869973705459549467323691805021848280271959676788157918049 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanH0) + ((q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanP6) / (13 : Rat))) = N3.frac (833595099042562770797382540291206287092495314179609170005409583451995444916990850123641632607559920869973705459549467323691805021848280271959676788157918049) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((48594052083 : Int) * 549755813888 - (24297026041 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G020082E0AtanUp - q11EdgeS001G020082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((833595099042562770797382540291206287092495314179609170005409583451995444916990850123641632607559920869973705459549467323691805021848280271959676788157918049 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (833595099059728196023088579117205316293671239013892080568928092422997730713661366478028393149346931174233348506533647513189334480872383551314357063014099809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanH0) + ((q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G020082E0AtanUp - q11EdgeS001G020082E0AtanDown)) = N3.frac (833595099059728196023088579117205316293671239013892080568928092422997730713661366478028393149346931174233348506533647513189334480872383551314357063014099809) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G020082E0AtanSeries.lo = N3.frac (833595099042562763670103148891639615734450517529928821084373053528776832684052258813447158319653397622915662326547816163212648558030084210927907220967183519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9ecedc5cabd823e3
  have hBridge52 : q11EdgeS001G020082E0AtanSeries.hi = N3.frac (833595099059728196023088579117205316293671239013892080568928092422997730713661366478028393149346931174233348506533647513189334480872383551314357063014099809) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_be9cd21d357627e8
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (833595099042562763670103148891639615734450517529928821084373053528776832684052258813447158319653397622915662326547816163212648558030084210927907220967183519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (833595099042562763670103148891639615734450517529928821084373053528776832684052258813447158319653397622915662326547816163212648558030084210927907220967183519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanH0) - ((q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanP6) / (13 : Rat))) = q11EdgeS001G020082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (833595099059728196023088579117205316293671239013892080568928092422997730713661366478028393149346931174233348506533647513189334480872383551314357063014099809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (833595099059728196023088579117205316293671239013892080568928092422997730713661366478028393149346931174233348506533647513189334480872383551314357063014099809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanH0) + ((q11EdgeS001G020082E0AtanDown * q11EdgeS001G020082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G020082E0AtanUp - q11EdgeS001G020082E0AtanDown)) = q11EdgeS001G020082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9726c135e062a03e : q11EdgeS001G020082E0AtanShifted.lo = N3.frac (833595099042562763670103148891639615734450517529928821084373053528776832684052258813447158319653397622915662326547816163212648558030084210927907220967183519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_96738f0e98d4e16e : q11EdgeS001G020082E0AtanShifted.hi = N3.frac (833595099059728196023088579117205316293671239013892080568928092422997730713661366478028393149346931174233348506533647513189334480872383551314357063014099809) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082E0AtanShifted_exact : atanS q11EdgeS001G020082E0AtanReduced = q11EdgeS001G020082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G020082E0AtanReduced q11EdgeS001G020082E0AtanRatio q11EdgeS001G020082E0AtanIndex q11EdgeS001G020082E0AtanSeries q11EdgeS001G020082E0AtanShifted
    q11EdgeS001G020082E0AtanIndex_exact q11EdgeS001G020082E0AtanRatio_exact q11EdgeS001G020082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082E0AtanSeries.lo = N3.frac (833595099042562763670103148891639615734450517529928821084373053528776832684052258813447158319653397622915662326547816163212648558030084210927907220967183519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9ecedc5cabd823e3
  have hBridge5 : q11EdgeS001G020082E0AtanSeries.hi = N3.frac (833595099059728196023088579117205316293671239013892080568928092422997730713661366478028393149346931174233348506533647513189334480872383551314357063014099809) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_be9cd21d357627e8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (833595099042562763670103148891639615734450517529928821084373053528776832684052258813447158319653397622915662326547816163212648558030084210927907220967183519 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (833595099042562763670103148891639615734450517529928821084373053528776832684052258813447158319653397622915662326547816163212648558030084210927907220967183519 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G020082E0AtanSeries.lo) = N3.frac (833595099042562763670103148891639615734450517529928821084373053528776832684052258813447158319653397622915662326547816163212648558030084210927907220967183519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (833595099059728196023088579117205316293671239013892080568928092422997730713661366478028393149346931174233348506533647513189334480872383551314357063014099809 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (833595099059728196023088579117205316293671239013892080568928092422997730713661366478028393149346931174233348506533647513189334480872383551314357063014099809 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G020082E0AtanSeries.hi) = N3.frac (833595099059728196023088579117205316293671239013892080568928092422997730713661366478028393149346931174233348506533647513189334480872383551314357063014099809) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G020082E0AtanShifted.lo = N3.frac (833595099042562763670103148891639615734450517529928821084373053528776832684052258813447158319653397622915662326547816163212648558030084210927907220967183519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9726c135e062a03e
  have hBridge17 : q11EdgeS001G020082E0AtanShifted.hi = N3.frac (833595099059728196023088579117205316293671239013892080568928092422997730713661366478028393149346931174233348506533647513189334480872383551314357063014099809) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_96738f0e98d4e16e
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (833595099042562763670103148891639615734450517529928821084373053528776832684052258813447158319653397622915662326547816163212648558030084210927907220967183519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (833595099042562763670103148891639615734450517529928821084373053528776832684052258813447158319653397622915662326547816163212648558030084210927907220967183519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G020082E0AtanSeries.lo) = q11EdgeS001G020082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (833595099059728196023088579117205316293671239013892080568928092422997730713661366478028393149346931174233348506533647513189334480872383551314357063014099809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (833595099059728196023088579117205316293671239013892080568928092422997730713661366478028393149346931174233348506533647513189334480872383551314357063014099809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G020082E0AtanSeries.hi) = q11EdgeS001G020082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G020082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_bd2adffca0f848c2 : q11EdgeS001G020082E0AtanPositive.lo = N3.frac (549563642756837995039793229380617231532592826134089926024006524767264408619742522217960113905077149939131030822195402399671632028724378558536118909256229947941984124319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_229e94a9491588c4 : q11EdgeS001G020082E0AtanPositive.hi = N3.frac (549563642757165399680894176825198873593854136036583722371128300758917606942661700567591443571586484796292295299307807358695072732349464448647984377997779193952875036493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082E0AtanPositive_exact : atanP q11EdgeS001G020082E0AtanMagnitude = q11EdgeS001G020082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G020082E0AtanMagnitude q11EdgeS001G020082E0AtanReduced q11EdgeS001G020082E0AtanShifted q11EdgeS001G020082E0AtanPositive
    q11EdgeS001G020082E0AtanReduced_exact q11EdgeS001G020082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082E0AtanMagnitude = N3.frac (12030380599479897313241) (531695096850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (531695096850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531695096849999999999 rfl
  have hInt7 : (1 : Int) * 531695096850000000000 < (12030380599479897313241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11498685502629897313240 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G020082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G020082E0AtanShifted.lo = N3.frac (833595099042562763670103148891639615734450517529928821084373053528776832684052258813447158319653397622915662326547816163212648558030084210927907220967183519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9726c135e062a03e
  have hBridge24 : q11EdgeS001G020082E0AtanShifted.hi = N3.frac (833595099059728196023088579117205316293671239013892080568928092422997730713661366478028393149346931174233348506533647513189334480872383551314357063014099809) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_96738f0e98d4e16e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (833595099059728196023088579117205316293671239013892080568928092422997730713661366478028393149346931174233348506533647513189334480872383551314357063014099809 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (549563642756837995039793229380617231532592826134089926024006524767264408619742522217960113905077149939131030822195402399671632028724378558536118909256229947941984124319971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G020082E0AtanShifted.hi) = N3.frac (549563642756837995039793229380617231532592826134089926024006524767264408619742522217960113905077149939131030822195402399671632028724378558536118909256229947941984124319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (833595099042562763670103148891639615734450517529928821084373053528776832684052258813447158319653397622915662326547816163212648558030084210927907220967183519 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (549563642757165399680894176825198873593854136036583722371128300758917606942661700567591443571586484796292295299307807358695072732349464448647984377997779193952875036493597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G020082E0AtanShifted.lo) = N3.frac (549563642757165399680894176825198873593854136036583722371128300758917606942661700567591443571586484796292295299307807358695072732349464448647984377997779193952875036493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G020082E0AtanPositive.lo = N3.frac (549563642756837995039793229380617231532592826134089926024006524767264408619742522217960113905077149939131030822195402399671632028724378558536118909256229947941984124319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd2adffca0f848c2
  have hBridge46 : q11EdgeS001G020082E0AtanPositive.hi = N3.frac (549563642757165399680894176825198873593854136036583722371128300758917606942661700567591443571586484796292295299307807358695072732349464448647984377997779193952875036493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_229e94a9491588c4
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (549563642756837995039793229380617231532592826134089926024006524767264408619742522217960113905077149939131030822195402399671632028724378558536118909256229947941984124319971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (549563642756837995039793229380617231532592826134089926024006524767264408619742522217960113905077149939131030822195402399671632028724378558536118909256229947941984124319971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G020082E0AtanShifted.hi) = q11EdgeS001G020082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (549563642757165399680894176825198873593854136036583722371128300758917606942661700567591443571586484796292295299307807358695072732349464448647984377997779193952875036493597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (549563642757165399680894176825198873593854136036583722371128300758917606942661700567591443571586484796292295299307807358695072732349464448647984377997779193952875036493597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G020082E0AtanShifted.lo) = q11EdgeS001G020082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G020082E0AtanValue_exact : atanI q11EdgeS001G020082E0AtanArgument = q11EdgeS001G020082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G020082E0AtanArgument q11EdgeS001G020082E0AtanMagnitude q11EdgeS001G020082E0AtanPositive q11EdgeS001G020082E0AtanValue
    q11EdgeS001G020082E0AtanMagnitude_exact q11EdgeS001G020082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082E0AtanArgument = N3.frac (12030380599479897313241) (531695096850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (531695096850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531695096849999999999 rfl
  have hInt7 : (0 : Int) * 531695096850000000000 ≤ (12030380599479897313241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12030380599479897313241 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G020082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G020082E0AtanPositive.lo = N3.frac (549563642756837995039793229380617231532592826134089926024006524767264408619742522217960113905077149939131030822195402399671632028724378558536118909256229947941984124319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd2adffca0f848c2
  have hBridge10 : q11EdgeS001G020082E0AtanPositive.hi = N3.frac (549563642757165399680894176825198873593854136036583722371128300758917606942661700567591443571586484796292295299307807358695072732349464448647984377997779193952875036493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_229e94a9491588c4
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1678546376481 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (549563642756837995039793229380617231532592826134089926024006524767264408619742522217960113905077149939131030822195402399671632028724378558536118909256229947941984124319971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 110830877812804426776142807593707527791609439073695096075130833251541138372248243373882166443901908612678843848580615246484911195935356611206151083879505742201263275114496 rfl
  have hInt13 : (549563642756837995039793229380617231532592826134089926024006524767264408619742522217960113905077149939131030822195402399671632028724378558536118909256229947941984124319971 : Int) * 1099511627776 < ((1678546376481 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 249154180616594280584072353279337403389051305467344585180423023379050528764100793063414955892085280740010830679070613754028251209116907866545761819595694257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G020082E0AtanPositive.lo) = N3.frac (1678546376481) 1099511627776 := root129_rdn_cert (1678546376481 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1678546376483 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (549563642757165399680894176825198873593854136036583722371128300758917606942661700567591443571586484796292295299307807358695072732349464448647984377997779193952875036493597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 110831029261725516943716460825073359191890557898362067898221653930368546527499738047543044804353075024295041938887253629004719855590156401400295905904447210190240871350271 rfl
  have hInt17 : (549563642757165399680894176825198873593854136036583722371128300758917606942661700567591443571586484796292295299307807358695072732349464448647984377997779193952875036493597 : Int) * 1099511627776 ≤ (1678546376483 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 249154029167673190416498700047971571988770186642677613357332202700223120608849298389754077531634114328394632588763975371508442549462108076351616997570752789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G020082E0AtanPositive.hi) = N3.frac (1678546376483) 1099511627776 := root129_rup_cert (1678546376483 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G020082E0AtanValue.lo = N3.frac (1678546376481) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G020082E0AtanValue.hi = N3.frac (1678546376483) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1678546376481 : Int) * 1099511627776 = (1678546376481 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G020082E0AtanPositive.lo) = q11EdgeS001G020082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1678546376483 : Int) * 1099511627776 = (1678546376483 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G020082E0AtanPositive.hi) = q11EdgeS001G020082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G020082E0 : EV := ⟨⟨((-36766115281 : Rat) / 274877906944), ((-36766115211 : Rat) / 274877906944)⟩, ⟨((1928145245557 : Rat) / 2199023255552), ((1928145245789 : Rat) / 2199023255552)⟩, ⟨((1678546376481 : Rat) / 1099511627776), ((1678546376483 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G020082E0AtU_exact : edge q11EdgeS001G020082E0U q11EdgeS001G020082Y = q11EdgeS001G020082E0 := by
  refine q11Edge082_exact q11EdgeS001G020082E0U q11EdgeS001G020082Y q11EdgeS001G020082E0LogArgument q11EdgeS001G020082E0AtanArgument q11EdgeS001G020082E0LogValue q11EdgeS001G020082E0AtanValue q11EdgeS001G020082E0
    q11EdgeS001G020082E0LogArgument_exact q11EdgeS001G020082E0AtanArgument_exact q11EdgeS001G020082E0LogValue_exact q11EdgeS001G020082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082E0U = N3.frac (12030380599479897313241) (5010781627963400045000) := rfl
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
  have hInt18 : (0 : Int) * 5010781627963400045000 ≤ (12030380599479897313241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12030380599479897313241 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G020082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002156325592680009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002156325592680008 rfl
  have hInt22 : (0 : Int) * 1002156325592680009 ≤ (106339019370000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106339019370000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G020082E0LogValue.lo = N3.frac (1928145245557) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G020082E0LogValue.hi = N3.frac (1928145245789) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1928145245557 : Int) * (2199023255552 : Int) = (1928145245557 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082E0LogValue.lo) = N3.frac (1928145245557) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1928145245789 : Int) * (2199023255552 : Int) = (1928145245789 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082E0LogValue.hi) = N3.frac (1928145245789) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G020082E0AtanValue.lo = N3.frac (1678546376481) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G020082E0AtanValue.hi = N3.frac (1678546376483) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1928145245557 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-270878009995 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082E0LogValue.lo) - (1 : Rat)) = N3.frac (-270878009995) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2203765065676845289291768659968000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12030380599479897313241 : Int) * (-270878009995 : Int) * (2203765065676845289291768659968000 : Int) = (-651753111253913943243533848768759 : Int) * 5010781627963400045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082E0LogValue.lo) - (1 : Rat))) = N3.frac (-651753111253913943243533848768759) (2203765065676845289291768659968000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (106339019370000000 : Int) * (1678546376481 : Int) * (8608457287800176911295971328 : Int) = (1394491997203565401851328125 : Int) * 1002156325592680009 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G020082Y * q11EdgeS001G020082E0AtanValue.lo) = N3.frac (1394491997203565401851328125) (8608457287800176911295971328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2203765065676845289291768659968000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2203765065676845289291768659968000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-651753111253913943243533848768759 : Int) * 8608457287800176911295971328 + (1394491997203565401851328125 : Int) * 2203765065676845289291768659968000) * (2203765065676845289291768659968000 : Int) = (-294763159969801200369593848768759 : Int) * 2203765065676845289291768659968000 * 8608457287800176911295971328 := rfl
  have hBridge57 : ((q11EdgeS001G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082E0AtanValue.lo)) = N3.frac (-294763159969801200369593848768759) (2203765065676845289291768659968000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1928145245789 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-270878009763 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082E0LogValue.hi) - (1 : Rat)) = N3.frac (-270878009763) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12030380599479897313241 : Int) * (-270878009763 : Int) * (11018825328384226446458843299840000 : Int) = (-3258765553478521417138333067171883 : Int) * 5010781627963400045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082E0LogValue.hi) - (1 : Rat))) = N3.frac (-3258765553478521417138333067171883) (11018825328384226446458843299840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (106339019370000000 : Int) * (1678546376483 : Int) * (8608457287800176911295971328 : Int) = (1394491997205226949028984375 : Int) * 1002156325592680009 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G020082Y * q11EdgeS001G020082E0AtanValue.hi) = N3.frac (1394491997205226949028984375) (8608457287800176911295971328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3258765553478521417138333067171883 : Int) * 8608457287800176911295971328 + (1394491997205226949028984375 : Int) * 11018825328384226446458843299840000) * (11018825328384226446458843299840000 : Int) = (-1473815797055830922381233067171883 : Int) * 11018825328384226446458843299840000 * 8608457287800176911295971328 := rfl
  have hBridge77 : ((q11EdgeS001G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082E0AtanValue.hi)) = N3.frac (-1473815797055830922381233067171883) (11018825328384226446458843299840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2203765065676845289291768659968000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-147064461124 : Int) * 2203765065676845289291768659968000 ≤ (-294763159969801200369593848768759 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 868119972520980111330529578582016 rfl
  have hInt80 : (-294763159969801200369593848768759 : Int) * 1099511627776 < ((-147064461124 : Int)+1) * 2203765065676845289291768659968000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1335645093155865177961239081385983 rfl
  have hBridge81 : (rdn ((q11EdgeS001G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082E0AtanValue.lo))) = N3.frac (-147064461124) 1099511627776 := root129_rdn_cert (-147064461124 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11018825328384226446458843299840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-147064460844 : Int)-1) * 11018825328384226446458843299840000 < (-1473815797055830922381233067171883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1216811531234969653116048655777791 rfl
  have hInt84 : (-1473815797055830922381233067171883 : Int) * 1099511627776 ≤ (-147064460844 : Int) * 11018825328384226446458843299840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9802013797149256793342794644062208 rfl
  have hBridge85 : (rup ((q11EdgeS001G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082E0AtanValue.hi))) = N3.frac (-147064460844) 1099511627776 := root129_rup_cert (-147064460844 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G020082E0.g.lo = N3.frac (-36766115281) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-147064461124 : Int) * 274877906944 = (-36766115281 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082E0AtanValue.lo))) = q11EdgeS001G020082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G020082E0.g.hi = N3.frac (-36766115211) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-147064460844 : Int) * 274877906944 = (-36766115211 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082E0AtanValue.hi))) = q11EdgeS001G020082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G020082E0.l.lo = N3.frac (1928145245557) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1928145245557 : Int) * 2199023255552 = (1928145245557 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082E0LogValue.lo) = q11EdgeS001G020082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G020082E0.l.hi = N3.frac (1928145245789) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1928145245789 : Int) * 2199023255552 = (1928145245789 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082E0LogValue.hi) = q11EdgeS001G020082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G020082E0.a.lo = N3.frac (1678546376481) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1678546376481 : Int) * 1099511627776 = (1678546376481 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G020082E0AtanValue.lo = q11EdgeS001G020082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G020082E0.a.hi = N3.frac (1678546376483) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1678546376483 : Int) * 1099511627776 = (1678546376483 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G020082E0AtanValue.hi = q11EdgeS001G020082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G020082E0_exact : edge (q11EdgeS001G020082X) q11EdgeS001G020082Y = q11EdgeS001G020082E0 := by
  rw [q11EdgeS001G020082E0U_exact]
  exact q11EdgeS001G020082E0AtU_exact

end Li2Lean.P0.Q11Data
end
