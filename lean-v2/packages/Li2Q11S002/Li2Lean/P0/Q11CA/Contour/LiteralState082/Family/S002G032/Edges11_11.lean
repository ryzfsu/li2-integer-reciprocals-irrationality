/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G032.Coordinates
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
def q11EdgeS002G032082F02U : Rat := ((24619911400457134258541 : Rat) / 5037412290602236045000)
def q11EdgeS002G032082F02LogArgument : Rat := ((607121006332095100104499698265131829831448681 : Rat) / 25375522585510466609490674353897242025000000)
def q11EdgeS002G032082F02AtanArgument : Rat := ((24619911400457134258541 : Rat) / 990438774350000000000)
theorem q11EdgeS002G032082F02U_exact : q11EdgeS002G032082X + frequencyEdge 2 = q11EdgeS002G032082F02U := by
  have hBridge1 : q11EdgeS002G032082X = N3.frac (12026380673951544146041) (5037412290602236045000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026380673951544146041 : Int) * 2 + (5 : Int) * 5037412290602236045000) * (5037412290602236045000 : Int) = (24619911400457134258541 : Int) * 5037412290602236045000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G032082X + frequencyEdge 2) = N3.frac (24619911400457134258541) (5037412290602236045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G032082F02U = N3.frac (24619911400457134258541) (5037412290602236045000) := rfl
  have hInt9 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24619911400457134258541 : Int) * 5037412290602236045000 = (24619911400457134258541 : Int) * 5037412290602236045000 := rfl
  have hBridge12 : (q11EdgeS002G032082X + frequencyEdge 2) = q11EdgeS002G032082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G032082F02LogArgument_exact : q11EdgeS002G032082F02U ^ 2 + q11EdgeS002G032082Y ^ 2 = q11EdgeS002G032082F02LogArgument := by
  have hBridge1 : q11EdgeS002G032082F02U = N3.frac (24619911400457134258541) (5037412290602236045000) := rfl
  have hInt2 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24619911400457134258541 : Int) * (24619911400457134258541 : Int) * (25375522585510466609490674353897242025000000 : Int) = (606140037366359169886577198265131829831448681 : Int) * 5037412290602236045000 * 5037412290602236045000 := rfl
  have hBridge6 : (q11EdgeS002G032082F02U * q11EdgeS002G032082F02U) = N3.frac (606140037366359169886577198265131829831448681) (25375522585510466609490674353897242025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F02U ^ 2) = (q11EdgeS002G032082F02U * q11EdgeS002G032082F02U) := pow_two q11EdgeS002G032082F02U
  have hBridge8 : (q11EdgeS002G032082F02U ^ 2) = N3.frac (606140037366359169886577198265131829831448681) (25375522585510466609490674353897242025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082Y = N3.frac (198087754870000000) (1007482458120447209) := rfl
  have hInt10 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1015020903420418664379626974155889681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (198087754870000000 : Int) * (198087754870000000 : Int) * (1015020903420418664379626974155889681 : Int) = (39238758629437208716900000000000000 : Int) * 1007482458120447209 * 1007482458120447209 := rfl
  have hBridge14 : (q11EdgeS002G032082Y * q11EdgeS002G032082Y) = N3.frac (39238758629437208716900000000000000) (1015020903420418664379626974155889681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G032082Y ^ 2) = (q11EdgeS002G032082Y * q11EdgeS002G032082Y) := pow_two q11EdgeS002G032082Y
  have hBridge16 : (q11EdgeS002G032082Y ^ 2) = N3.frac (39238758629437208716900000000000000) (1015020903420418664379626974155889681) := hBridge15.trans hBridge14
  have hInt17 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1015020903420418664379626974155889681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((606140037366359169886577198265131829831448681 : Int) * 1015020903420418664379626974155889681 + (39238758629437208716900000000000000 : Int) * 25375522585510466609490674353897242025000000) * (25375522585510466609490674353897242025000000 : Int) = (607121006332095100104499698265131829831448681 : Int) * 25375522585510466609490674353897242025000000 * 1015020903420418664379626974155889681 := rfl
  have hBridge21 : ((q11EdgeS002G032082F02U ^ 2) + (q11EdgeS002G032082Y ^ 2)) = N3.frac (607121006332095100104499698265131829831448681) (25375522585510466609490674353897242025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G032082F02LogArgument = N3.frac (607121006332095100104499698265131829831448681) (25375522585510466609490674353897242025000000) := rfl
  have hInt23 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (607121006332095100104499698265131829831448681 : Int) * 25375522585510466609490674353897242025000000 = (607121006332095100104499698265131829831448681 : Int) * 25375522585510466609490674353897242025000000 := rfl
  have hBridge26 : ((q11EdgeS002G032082F02U ^ 2) + (q11EdgeS002G032082Y ^ 2)) = q11EdgeS002G032082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G032082F02AtanArgument_exact : q11EdgeS002G032082F02U / q11EdgeS002G032082Y = q11EdgeS002G032082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G032082F02U = N3.frac (24619911400457134258541) (5037412290602236045000) := rfl
  have hBridge2 : q11EdgeS002G032082Y = N3.frac (198087754870000000) (1007482458120447209) := rfl
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (198087754870000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24619911400457134258541 : Int) * 1007482458120447209 * (990438774350000000000 : Int) = (24619911400457134258541 : Int) * 5037412290602236045000 * (198087754870000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G032082F02U / q11EdgeS002G032082Y) = N3.frac (24619911400457134258541) (990438774350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G032082F02AtanArgument = N3.frac (24619911400457134258541) (990438774350000000000) := rfl
  have hInt10 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24619911400457134258541 : Int) * 990438774350000000000 = (24619911400457134258541 : Int) * 990438774350000000000 := rfl
  have hBridge13 : (q11EdgeS002G032082F02U / q11EdgeS002G032082Y) = q11EdgeS002G032082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G032082F02LogK : Int := 5
def q11EdgeS002G032082F02LogDown : Rat := ((411036242997 : Rat) / 549755813888)
def q11EdgeS002G032082F02LogUp : Rat := ((822072485995 : Rat) / 1099511627776)
def q11EdgeS002G032082F02LogY : Rat := ((-138719570891 : Rat) / 960792056885)
theorem q11EdgeS002G032082F02LogK_exact : logRed q11EdgeS002G032082F02LogArgument = q11EdgeS002G032082F02LogK := by
  have hBridge1 : q11EdgeS002G032082F02LogArgument = N3.frac (607121006332095100104499698265131829831448681) (25375522585510466609490674353897242025000000) := rfl
  have hInt2 : (25375522585510466609490674353897242025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11330821108641321991072891144186842392778279 : Int) * 607121006332095100104499698265131829831448681 + (271095087435767970829263628355012869343947000 : Int) * 25375522585510466609490674353897242025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G032082F02LogArgument.num = (607121006332095100104499698265131829831448681 : Int) ∧ q11EdgeS002G032082F02LogArgument.den = (25375522585510466609490674353897242025000000 : Nat) := N3.canonical hInt2 (-11330821108641321991072891144186842392778279) (271095087435767970829263628355012869343947000) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 607121006332095100104499698265131829831448681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (607121006332095100104499698265131829831448681 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 607121006332095100104499698265131829831448681 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25375522585510466609490674353897242025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25375522585510466609490674353897242025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25375522585510466609490674353897242025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (406008361368167465751850789662355872400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (607121006332095100104499698265131829831448681 : Int) * 1 * (406008361368167465751850789662355872400000000 : Int) = (607121006332095100104499698265131829831448681 : Int) * 25375522585510466609490674353897242025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G032082F02LogArgument / pow2z (4 : Int)) = N3.frac (607121006332095100104499698265131829831448681) (406008361368167465751850789662355872400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (406008361368167465751850789662355872400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406008361368167465751850789662355872399999999 rfl
  have hInt41 : (4 : Int) * 406008361368167465751850789662355872400000000 < (607121006332095100104499698265131829831448681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197329573523615437306095936145971999894346042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G032082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G032082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G032082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 607121006332095100104499698265131829831448681 : Int) - (Nat.log2 25375522585510466609490674353897242025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G032082F02LogArgument (4) he hBridge42
theorem q11EdgeS002G032082F02LogDown_exact : rdn (q11EdgeS002G032082F02LogArgument / pow2z q11EdgeS002G032082F02LogK) = q11EdgeS002G032082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G032082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G032082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G032082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F02LogArgument = N3.frac (607121006332095100104499698265131829831448681) (25375522585510466609490674353897242025000000) := rfl
  have hInt10 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (812016722736334931503701579324711744800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (607121006332095100104499698265131829831448681 : Int) * 1 * (812016722736334931503701579324711744800000000 : Int) = (607121006332095100104499698265131829831448681 : Int) * 25375522585510466609490674353897242025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F02LogArgument / pow2z q11EdgeS002G032082F02LogK) = N3.frac (607121006332095100104499698265131829831448681) (812016722736334931503701579324711744800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (812016722736334931503701579324711744800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (822072485994 : Int) * 812016722736334931503701579324711744800000000 ≤ (607121006332095100104499698265131829831448681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 645607414862465013026165636020272631318163456 rfl
  have hInt18 : (607121006332095100104499698265131829831448681 : Int) * 1099511627776 < ((822072485994 : Int)+1) * 812016722736334931503701579324711744800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166409307873869918477535943304439113481836543 rfl
  have hBridge19 : (rdn (q11EdgeS002G032082F02LogArgument / pow2z q11EdgeS002G032082F02LogK)) = N3.frac (822072485994) 1099511627776 := root129_rdn_cert (822072485994 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G032082F02LogDown = N3.frac (411036242997) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (822072485994 : Int) * 549755813888 = (411036242997 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G032082F02LogArgument / pow2z q11EdgeS002G032082F02LogK)) = q11EdgeS002G032082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G032082F02LogUp_exact : rup (q11EdgeS002G032082F02LogArgument / pow2z q11EdgeS002G032082F02LogK) = q11EdgeS002G032082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G032082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G032082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G032082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F02LogArgument = N3.frac (607121006332095100104499698265131829831448681) (25375522585510466609490674353897242025000000) := rfl
  have hInt10 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (812016722736334931503701579324711744800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (607121006332095100104499698265131829831448681 : Int) * 1 * (812016722736334931503701579324711744800000000 : Int) = (607121006332095100104499698265131829831448681 : Int) * 25375522585510466609490674353897242025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F02LogArgument / pow2z q11EdgeS002G032082F02LogK) = N3.frac (607121006332095100104499698265131829831448681) (812016722736334931503701579324711744800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (812016722736334931503701579324711744800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((822072485995 : Int)-1) * 812016722736334931503701579324711744800000000 < (607121006332095100104499698265131829831448681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 645607414862465013026165636020272631318163455 rfl
  have hInt18 : (607121006332095100104499698265131829831448681 : Int) * 1099511627776 ≤ (822072485995 : Int) * 812016722736334931503701579324711744800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166409307873869918477535943304439113481836544 rfl
  have hBridge19 : (rup (q11EdgeS002G032082F02LogArgument / pow2z q11EdgeS002G032082F02LogK)) = N3.frac (822072485995) 1099511627776 := root129_rup_cert (822072485995 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G032082F02LogUp = N3.frac (822072485995) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (822072485995 : Int) * 1099511627776 = (822072485995 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G032082F02LogArgument / pow2z q11EdgeS002G032082F02LogK)) = q11EdgeS002G032082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G032082F02LogY_exact : logCoordinate q11EdgeS002G032082F02LogDown = q11EdgeS002G032082F02LogY := by
  have hBridge1 : q11EdgeS002G032082F02LogDown = N3.frac (411036242997) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((411036242997 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-138719570891 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G032082F02LogDown - (1 : Rat)) = N3.frac (-138719570891) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((411036242997 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (960792056885 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G032082F02LogDown + (1 : Rat)) = N3.frac (960792056885) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (960792056885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (960792056885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-138719570891 : Int) * 549755813888 * (960792056885 : Int) = (-138719570891 : Int) * 549755813888 * (960792056885 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G032082F02LogDown - (1 : Rat)) / (q11EdgeS002G032082F02LogDown + (1 : Rat))) = N3.frac (-138719570891) (960792056885) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G032082F02LogDown = ((q11EdgeS002G032082F02LogDown - (1 : Rat)) / (q11EdgeS002G032082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G032082F02LogDown = N3.frac (-138719570891) (960792056885) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G032082F02LogY = N3.frac (-138719570891) (960792056885) := rfl
  have hInt23 : (960792056885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (960792056885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-138719570891 : Int) * 960792056885 = (-138719570891 : Int) * 960792056885 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G032082F02LogDown = q11EdgeS002G032082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G032082F02LogH0 : Rat := ((42528486542537506101437698694730603164584290847049902391353257749607474693447183826449948905587786565903292900297081111508 : Rat) / 42231313502325652921893880501352765119634219676406099868490110290618630872698332863133880878054940756328112185487177734375)
def q11EdgeS002G032082F02LogH1 : Rat := ((15443080450462963084077311133676084357786016170247359945752100216632188106184402964193297138950293 : Rat) / 45748386478808706240667172728591594487693392445187358797529235229636455290836749731789355274609375)
def q11EdgeS002G032082F02LogH2 : Rat := ((10061689446328842598650267511498826587076257276584771462409371084457018528 : Rat) / 49558365389207979489043894100488785185007500805596144752131440993834484375)
def q11EdgeS002G032082F02LogH3 : Rat := ((7795844622322648010871030422925204073116245005213 : Rat) / 53685643780855869449362309289857217674022620239375)
def q11EdgeS002G032082F02LogH4 : Rat := ((938865746949095309612764 : Rat) / 8308092389159781683129025)
def q11EdgeS002G032082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G032082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G032082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G032082F02LogP1 : Rat := ((19243119348183174533881 : Rat) / 923121376573309075903225)
def q11EdgeS002G032082F02LogP2 : Rat := ((370297642248421643938006258169038521616922161 : Rat) / 852153075886601102370830306188209804349565400625)
def q11EdgeS002G032082F02LogP3 : Rat := ((7125681724137213856941503066554004275484485660252184087283034236841 : Rat) / 786640720463618722048315779372837860079484139771367377017959380854515625)
def q11EdgeS002G032082F02LogP4 : Rat := ((137120343854740062005727936339337965400949789936703309945517599224201736715720714732909921 : Rat) / 726164864742995337153447186168120547423704641987100933294114844914864369695821424314116750390625)
def q11EdgeS002G032082F02LogP5 : Rat := ((2638623141860678343764337392225942948209029753563957041994571032798806287392662581778460378862428452189935533401 : Rat) / 670338309560724649553871119069091509835463804387398410610954131597121124963465601002125093302459377084573209293447265625)
def q11EdgeS002G032082F02LogP6 : Rat := ((50775340033703096721394065519404411118957148571688141659110916481900314951695259905203086261375786702505793430415087077558167281659281 : Rat) / 618803623091521130850076318380134129165241836819593392723854097794463757992395145653322295653468312099080207435249761884208792380821953369140625)
theorem q11EdgeS002G032082F02LogH6_exact : hsum (q11EdgeS002G032082F02LogY ^ 2) 6 0 = q11EdgeS002G032082F02LogH6 := by
  have hBridge1 : q11EdgeS002G032082F02LogY = N3.frac (-138719570891) (960792056885) := rfl
  have hInt2 : (960792056885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960792056885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (923121376573309075903225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138719570891 : Int) * (-138719570891 : Int) * (923121376573309075903225 : Int) = (19243119348183174533881 : Int) * 960792056885 * 960792056885 := rfl
  have hBridge6 : (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogY) = N3.frac (19243119348183174533881) (923121376573309075903225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F02LogY ^ 2) = (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogY) := pow_two q11EdgeS002G032082F02LogY
  have hBridge8 : (q11EdgeS002G032082F02LogY ^ 2) = N3.frac (19243119348183174533881) (923121376573309075903225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G032082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G032082F02LogH5_exact : hsum (q11EdgeS002G032082F02LogY ^ 2) 5 1 = q11EdgeS002G032082F02LogH5 := by
  have hBridge1 : q11EdgeS002G032082F02LogY = N3.frac (-138719570891) (960792056885) := rfl
  have hInt2 : (960792056885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960792056885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (923121376573309075903225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138719570891 : Int) * (-138719570891 : Int) * (923121376573309075903225 : Int) = (19243119348183174533881 : Int) * 960792056885 * 960792056885 := rfl
  have hBridge6 : (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogY) = N3.frac (19243119348183174533881) (923121376573309075903225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F02LogY ^ 2) = (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogY) := pow_two q11EdgeS002G032082F02LogY
  have hBridge8 : (q11EdgeS002G032082F02LogY ^ 2) = N3.frac (19243119348183174533881) (923121376573309075903225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (923121376573309075903225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19243119348183174533881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 923121376573309075903225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G032082F02LogY ^ 2) * q11EdgeS002G032082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G032082F02LogY ^ 2) * q11EdgeS002G032082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G032082F02LogY ^ 2) * q11EdgeS002G032082F02LogH6)) = q11EdgeS002G032082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082F02LogY ^ 2) 5 0 q11EdgeS002G032082F02LogH6 q11EdgeS002G032082F02LogH5 q11EdgeS002G032082F02LogH6_exact hBridge32
theorem q11EdgeS002G032082F02LogH4_exact : hsum (q11EdgeS002G032082F02LogY ^ 2) 4 2 = q11EdgeS002G032082F02LogH4 := by
  have hBridge1 : q11EdgeS002G032082F02LogY = N3.frac (-138719570891) (960792056885) := rfl
  have hInt2 : (960792056885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960792056885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (923121376573309075903225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138719570891 : Int) * (-138719570891 : Int) * (923121376573309075903225 : Int) = (19243119348183174533881 : Int) * 960792056885 * 960792056885 := rfl
  have hBridge6 : (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogY) = N3.frac (19243119348183174533881) (923121376573309075903225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F02LogY ^ 2) = (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogY) := pow_two q11EdgeS002G032082F02LogY
  have hBridge8 : (q11EdgeS002G032082F02LogY ^ 2) = N3.frac (19243119348183174533881) (923121376573309075903225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F02LogH4 = N3.frac (938865746949095309612764) (8308092389159781683129025) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (923121376573309075903225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (923121376573309075903225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19243119348183174533881 : Int) * (1 : Int) * (923121376573309075903225 : Int) = (1749374486198470412171 : Int) * 923121376573309075903225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G032082F02LogY ^ 2) * q11EdgeS002G032082F02LogH5) = N3.frac (1749374486198470412171) (923121376573309075903225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (923121376573309075903225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8308092389159781683129025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 923121376573309075903225 + (1749374486198470412171 : Int) * 9) * (8308092389159781683129025 : Int) = (938865746949095309612764 : Int) * 9 * 923121376573309075903225 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G032082F02LogY ^ 2) * q11EdgeS002G032082F02LogH5)) = N3.frac (938865746949095309612764) (8308092389159781683129025) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8308092389159781683129025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8308092389159781683129025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (938865746949095309612764 : Int) * 8308092389159781683129025 = (938865746949095309612764 : Int) * 8308092389159781683129025 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G032082F02LogY ^ 2) * q11EdgeS002G032082F02LogH5)) = q11EdgeS002G032082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082F02LogY ^ 2) 4 1 q11EdgeS002G032082F02LogH5 q11EdgeS002G032082F02LogH4 q11EdgeS002G032082F02LogH5_exact hBridge32
theorem q11EdgeS002G032082F02LogH3_exact : hsum (q11EdgeS002G032082F02LogY ^ 2) 3 3 = q11EdgeS002G032082F02LogH3 := by
  have hBridge1 : q11EdgeS002G032082F02LogY = N3.frac (-138719570891) (960792056885) := rfl
  have hInt2 : (960792056885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960792056885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (923121376573309075903225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138719570891 : Int) * (-138719570891 : Int) * (923121376573309075903225 : Int) = (19243119348183174533881 : Int) * 960792056885 * 960792056885 := rfl
  have hBridge6 : (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogY) = N3.frac (19243119348183174533881) (923121376573309075903225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F02LogY ^ 2) = (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogY) := pow_two q11EdgeS002G032082F02LogY
  have hBridge8 : (q11EdgeS002G032082F02LogY ^ 2) = N3.frac (19243119348183174533881) (923121376573309075903225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F02LogH3 = N3.frac (7795844622322648010871030422925204073116245005213) (53685643780855869449362309289857217674022620239375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082F02LogH4 = N3.frac (938865746949095309612764) (8308092389159781683129025) := rfl
  have hInt19 : (923121376573309075903225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8308092389159781683129025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7669377682979409921337472755693888239146088605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19243119348183174533881 : Int) * (938865746949095309612764 : Int) * (7669377682979409921337472755693888239146088605625 : Int) = (18066705620462584219079666747330833424308057084 : Int) * 923121376573309075903225 * 8308092389159781683129025 := rfl
  have hBridge23 : ((q11EdgeS002G032082F02LogY ^ 2) * q11EdgeS002G032082F02LogH4) = N3.frac (18066705620462584219079666747330833424308057084) (7669377682979409921337472755693888239146088605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7669377682979409921337472755693888239146088605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53685643780855869449362309289857217674022620239375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7669377682979409921337472755693888239146088605625 + (18066705620462584219079666747330833424308057084 : Int) * 7) * (53685643780855869449362309289857217674022620239375 : Int) = (7795844622322648010871030422925204073116245005213 : Int) * 7 * 7669377682979409921337472755693888239146088605625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G032082F02LogY ^ 2) * q11EdgeS002G032082F02LogH4)) = N3.frac (7795844622322648010871030422925204073116245005213) (53685643780855869449362309289857217674022620239375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53685643780855869449362309289857217674022620239375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53685643780855869449362309289857217674022620239375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7795844622322648010871030422925204073116245005213 : Int) * 53685643780855869449362309289857217674022620239375 = (7795844622322648010871030422925204073116245005213 : Int) * 53685643780855869449362309289857217674022620239375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G032082F02LogY ^ 2) * q11EdgeS002G032082F02LogH4)) = q11EdgeS002G032082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082F02LogY ^ 2) 3 2 q11EdgeS002G032082F02LogH4 q11EdgeS002G032082F02LogH3 q11EdgeS002G032082F02LogH4_exact hBridge32
theorem q11EdgeS002G032082F02LogH2_exact : hsum (q11EdgeS002G032082F02LogY ^ 2) 2 4 = q11EdgeS002G032082F02LogH2 := by
  have hBridge1 : q11EdgeS002G032082F02LogY = N3.frac (-138719570891) (960792056885) := rfl
  have hInt2 : (960792056885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960792056885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (923121376573309075903225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138719570891 : Int) * (-138719570891 : Int) * (923121376573309075903225 : Int) = (19243119348183174533881 : Int) * 960792056885 * 960792056885 := rfl
  have hBridge6 : (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogY) = N3.frac (19243119348183174533881) (923121376573309075903225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F02LogY ^ 2) = (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogY) := pow_two q11EdgeS002G032082F02LogY
  have hBridge8 : (q11EdgeS002G032082F02LogY ^ 2) = N3.frac (19243119348183174533881) (923121376573309075903225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F02LogH2 = N3.frac (10061689446328842598650267511498826587076257276584771462409371084457018528) (49558365389207979489043894100488785185007500805596144752131440993834484375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082F02LogH3 = N3.frac (7795844622322648010871030422925204073116245005213) (53685643780855869449362309289857217674022620239375) := rfl
  have hInt19 : (923121376573309075903225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53685643780855869449362309289857217674022620239375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49558365389207979489043894100488785185007500805596144752131440993834484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19243119348183174533881 : Int) * (7795844622322648010871030422925204073116245005213 : Int) * (49558365389207979489043894100488785185007500805596144752131440993834484375 : Int) = (150016368487246700841488691401069550074757115465542511983082885690121653 : Int) * 923121376573309075903225 * 53685643780855869449362309289857217674022620239375 := rfl
  have hBridge23 : ((q11EdgeS002G032082F02LogY ^ 2) * q11EdgeS002G032082F02LogH3) = N3.frac (150016368487246700841488691401069550074757115465542511983082885690121653) (49558365389207979489043894100488785185007500805596144752131440993834484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49558365389207979489043894100488785185007500805596144752131440993834484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (49558365389207979489043894100488785185007500805596144752131440993834484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49558365389207979489043894100488785185007500805596144752131440993834484375 + (150016368487246700841488691401069550074757115465542511983082885690121653 : Int) * 5) * (49558365389207979489043894100488785185007500805596144752131440993834484375 : Int) = (10061689446328842598650267511498826587076257276584771462409371084457018528 : Int) * 5 * 49558365389207979489043894100488785185007500805596144752131440993834484375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G032082F02LogY ^ 2) * q11EdgeS002G032082F02LogH3)) = N3.frac (10061689446328842598650267511498826587076257276584771462409371084457018528) (49558365389207979489043894100488785185007500805596144752131440993834484375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49558365389207979489043894100488785185007500805596144752131440993834484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49558365389207979489043894100488785185007500805596144752131440993834484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10061689446328842598650267511498826587076257276584771462409371084457018528 : Int) * 49558365389207979489043894100488785185007500805596144752131440993834484375 = (10061689446328842598650267511498826587076257276584771462409371084457018528 : Int) * 49558365389207979489043894100488785185007500805596144752131440993834484375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G032082F02LogY ^ 2) * q11EdgeS002G032082F02LogH3)) = q11EdgeS002G032082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082F02LogY ^ 2) 2 3 q11EdgeS002G032082F02LogH3 q11EdgeS002G032082F02LogH2 q11EdgeS002G032082F02LogH3_exact hBridge32
theorem q11EdgeS002G032082F02LogH1_exact : hsum (q11EdgeS002G032082F02LogY ^ 2) 1 5 = q11EdgeS002G032082F02LogH1 := by
  have hBridge1 : q11EdgeS002G032082F02LogY = N3.frac (-138719570891) (960792056885) := rfl
  have hInt2 : (960792056885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960792056885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (923121376573309075903225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138719570891 : Int) * (-138719570891 : Int) * (923121376573309075903225 : Int) = (19243119348183174533881 : Int) * 960792056885 * 960792056885 := rfl
  have hBridge6 : (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogY) = N3.frac (19243119348183174533881) (923121376573309075903225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F02LogY ^ 2) = (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogY) := pow_two q11EdgeS002G032082F02LogY
  have hBridge8 : (q11EdgeS002G032082F02LogY ^ 2) = N3.frac (19243119348183174533881) (923121376573309075903225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F02LogH1 = N3.frac (15443080450462963084077311133676084357786016170247359945752100216632188106184402964193297138950293) (45748386478808706240667172728591594487693392445187358797529235229636455290836749731789355274609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082F02LogH2 = N3.frac (10061689446328842598650267511498826587076257276584771462409371084457018528) (49558365389207979489043894100488785185007500805596144752131440993834484375) := rfl
  have hInt19 : (923121376573309075903225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49558365389207979489043894100488785185007500805596144752131440993834484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45748386478808706240667172728591594487693392445187358797529235229636455290836749731789355274609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19243119348183174533881 : Int) * (10061689446328842598650267511498826587076257276584771462409371084457018528 : Int) * (45748386478808706240667172728591594487693392445187358797529235229636455290836749731789355274609375 : Int) = (193618290860061003854920224145552861888218688518240346575688473420036342572153053596845380747168 : Int) * 923121376573309075903225 * 49558365389207979489043894100488785185007500805596144752131440993834484375 := rfl
  have hBridge23 : ((q11EdgeS002G032082F02LogY ^ 2) * q11EdgeS002G032082F02LogH2) = N3.frac (193618290860061003854920224145552861888218688518240346575688473420036342572153053596845380747168) (45748386478808706240667172728591594487693392445187358797529235229636455290836749731789355274609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45748386478808706240667172728591594487693392445187358797529235229636455290836749731789355274609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (45748386478808706240667172728591594487693392445187358797529235229636455290836749731789355274609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45748386478808706240667172728591594487693392445187358797529235229636455290836749731789355274609375 + (193618290860061003854920224145552861888218688518240346575688473420036342572153053596845380747168 : Int) * 3) * (45748386478808706240667172728591594487693392445187358797529235229636455290836749731789355274609375 : Int) = (15443080450462963084077311133676084357786016170247359945752100216632188106184402964193297138950293 : Int) * 3 * 45748386478808706240667172728591594487693392445187358797529235229636455290836749731789355274609375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G032082F02LogY ^ 2) * q11EdgeS002G032082F02LogH2)) = N3.frac (15443080450462963084077311133676084357786016170247359945752100216632188106184402964193297138950293) (45748386478808706240667172728591594487693392445187358797529235229636455290836749731789355274609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45748386478808706240667172728591594487693392445187358797529235229636455290836749731789355274609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45748386478808706240667172728591594487693392445187358797529235229636455290836749731789355274609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15443080450462963084077311133676084357786016170247359945752100216632188106184402964193297138950293 : Int) * 45748386478808706240667172728591594487693392445187358797529235229636455290836749731789355274609375 = (15443080450462963084077311133676084357786016170247359945752100216632188106184402964193297138950293 : Int) * 45748386478808706240667172728591594487693392445187358797529235229636455290836749731789355274609375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G032082F02LogY ^ 2) * q11EdgeS002G032082F02LogH2)) = q11EdgeS002G032082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082F02LogY ^ 2) 1 4 q11EdgeS002G032082F02LogH2 q11EdgeS002G032082F02LogH1 q11EdgeS002G032082F02LogH2_exact hBridge32
theorem q11EdgeS002G032082F02LogH0_exact : hsum (q11EdgeS002G032082F02LogY ^ 2) 0 6 = q11EdgeS002G032082F02LogH0 := by
  have hBridge1 : q11EdgeS002G032082F02LogY = N3.frac (-138719570891) (960792056885) := rfl
  have hInt2 : (960792056885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960792056885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (923121376573309075903225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138719570891 : Int) * (-138719570891 : Int) * (923121376573309075903225 : Int) = (19243119348183174533881 : Int) * 960792056885 * 960792056885 := rfl
  have hBridge6 : (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogY) = N3.frac (19243119348183174533881) (923121376573309075903225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F02LogY ^ 2) = (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogY) := pow_two q11EdgeS002G032082F02LogY
  have hBridge8 : (q11EdgeS002G032082F02LogY ^ 2) = N3.frac (19243119348183174533881) (923121376573309075903225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F02LogH0 = N3.frac (42528486542537506101437698694730603164584290847049902391353257749607474693447183826449948905587786565903292900297081111508) (42231313502325652921893880501352765119634219676406099868490110290618630872698332863133880878054940756328112185487177734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082F02LogH1 = N3.frac (15443080450462963084077311133676084357786016170247359945752100216632188106184402964193297138950293) (45748386478808706240667172728591594487693392445187358797529235229636455290836749731789355274609375) := rfl
  have hInt19 : (923121376573309075903225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45748386478808706240667172728591594487693392445187358797529235229636455290836749731789355274609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42231313502325652921893880501352765119634219676406099868490110290618630872698332863133880878054940756328112185487177734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19243119348183174533881 : Int) * (15443080450462963084077311133676084357786016170247359945752100216632188106184402964193297138950293 : Int) * (42231313502325652921893880501352765119634219676406099868490110290618630872698332863133880878054940756328112185487177734375 : Int) = (297173040211853179543818193377838044950071170643802522863147458988843820748850963316068027532845809575180714809903377133 : Int) * 923121376573309075903225 * 45748386478808706240667172728591594487693392445187358797529235229636455290836749731789355274609375 := rfl
  have hBridge23 : ((q11EdgeS002G032082F02LogY ^ 2) * q11EdgeS002G032082F02LogH1) = N3.frac (297173040211853179543818193377838044950071170643802522863147458988843820748850963316068027532845809575180714809903377133) (42231313502325652921893880501352765119634219676406099868490110290618630872698332863133880878054940756328112185487177734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42231313502325652921893880501352765119634219676406099868490110290618630872698332863133880878054940756328112185487177734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42231313502325652921893880501352765119634219676406099868490110290618630872698332863133880878054940756328112185487177734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42231313502325652921893880501352765119634219676406099868490110290618630872698332863133880878054940756328112185487177734375 + (297173040211853179543818193377838044950071170643802522863147458988843820748850963316068027532845809575180714809903377133 : Int) * 1) * (42231313502325652921893880501352765119634219676406099868490110290618630872698332863133880878054940756328112185487177734375 : Int) = (42528486542537506101437698694730603164584290847049902391353257749607474693447183826449948905587786565903292900297081111508 : Int) * 1 * 42231313502325652921893880501352765119634219676406099868490110290618630872698332863133880878054940756328112185487177734375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G032082F02LogY ^ 2) * q11EdgeS002G032082F02LogH1)) = N3.frac (42528486542537506101437698694730603164584290847049902391353257749607474693447183826449948905587786565903292900297081111508) (42231313502325652921893880501352765119634219676406099868490110290618630872698332863133880878054940756328112185487177734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42231313502325652921893880501352765119634219676406099868490110290618630872698332863133880878054940756328112185487177734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42231313502325652921893880501352765119634219676406099868490110290618630872698332863133880878054940756328112185487177734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42528486542537506101437698694730603164584290847049902391353257749607474693447183826449948905587786565903292900297081111508 : Int) * 42231313502325652921893880501352765119634219676406099868490110290618630872698332863133880878054940756328112185487177734375 = (42528486542537506101437698694730603164584290847049902391353257749607474693447183826449948905587786565903292900297081111508 : Int) * 42231313502325652921893880501352765119634219676406099868490110290618630872698332863133880878054940756328112185487177734375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G032082F02LogY ^ 2) * q11EdgeS002G032082F02LogH1)) = q11EdgeS002G032082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082F02LogY ^ 2) 0 5 q11EdgeS002G032082F02LogH1 q11EdgeS002G032082F02LogH0 q11EdgeS002G032082F02LogH1_exact hBridge32
theorem q11EdgeS002G032082F02LogP0_exact : (q11EdgeS002G032082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G032082F02LogP0 := by
  have hBridge1 : q11EdgeS002G032082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G032082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G032082F02LogP1_exact : (q11EdgeS002G032082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G032082F02LogP1 := by
  have hBridge1 : q11EdgeS002G032082F02LogP1 = N3.frac (19243119348183174533881) (923121376573309075903225) := rfl
  have hBridge2 : q11EdgeS002G032082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G032082F02LogY = N3.frac (-138719570891) (960792056885) := rfl
  have hInt4 : (960792056885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960792056885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923121376573309075903225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138719570891 : Int) * (-138719570891 : Int) * (923121376573309075903225 : Int) = (19243119348183174533881 : Int) * 960792056885 * 960792056885 := rfl
  have hBridge8 : (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogY) = N3.frac (19243119348183174533881) (923121376573309075903225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F02LogY ^ 2) = (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogY) := pow_two q11EdgeS002G032082F02LogY
  have hBridge10 : (q11EdgeS002G032082F02LogY ^ 2) = N3.frac (19243119348183174533881) (923121376573309075903225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (923121376573309075903225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (923121376573309075903225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19243119348183174533881 : Int) * (923121376573309075903225 : Int) = (19243119348183174533881 : Int) * 1 * 923121376573309075903225 := rfl
  have hBridge15 : (q11EdgeS002G032082F02LogP0 * (q11EdgeS002G032082F02LogY ^ 2)) = N3.frac (19243119348183174533881) (923121376573309075903225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (923121376573309075903225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (923121376573309075903225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19243119348183174533881 : Int) * 923121376573309075903225 = (19243119348183174533881 : Int) * 923121376573309075903225 := rfl
  have hBridge19 : (q11EdgeS002G032082F02LogP0 * (q11EdgeS002G032082F02LogY ^ 2)) = q11EdgeS002G032082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F02LogY ^ 2) 0 q11EdgeS002G032082F02LogP0 q11EdgeS002G032082F02LogP1 q11EdgeS002G032082F02LogP0_exact hBridge19
theorem q11EdgeS002G032082F02LogP2_exact : (q11EdgeS002G032082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G032082F02LogP2 := by
  have hBridge1 : q11EdgeS002G032082F02LogP2 = N3.frac (370297642248421643938006258169038521616922161) (852153075886601102370830306188209804349565400625) := rfl
  have hBridge2 : q11EdgeS002G032082F02LogP1 = N3.frac (19243119348183174533881) (923121376573309075903225) := rfl
  have hBridge3 : q11EdgeS002G032082F02LogY = N3.frac (-138719570891) (960792056885) := rfl
  have hInt4 : (960792056885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960792056885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923121376573309075903225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138719570891 : Int) * (-138719570891 : Int) * (923121376573309075903225 : Int) = (19243119348183174533881 : Int) * 960792056885 * 960792056885 := rfl
  have hBridge8 : (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogY) = N3.frac (19243119348183174533881) (923121376573309075903225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F02LogY ^ 2) = (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogY) := pow_two q11EdgeS002G032082F02LogY
  have hBridge10 : (q11EdgeS002G032082F02LogY ^ 2) = N3.frac (19243119348183174533881) (923121376573309075903225) := hBridge9.trans hBridge8
  have hInt11 : (923121376573309075903225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (923121376573309075903225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (852153075886601102370830306188209804349565400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19243119348183174533881 : Int) * (19243119348183174533881 : Int) * (852153075886601102370830306188209804349565400625 : Int) = (370297642248421643938006258169038521616922161 : Int) * 923121376573309075903225 * 923121376573309075903225 := rfl
  have hBridge15 : (q11EdgeS002G032082F02LogP1 * (q11EdgeS002G032082F02LogY ^ 2)) = N3.frac (370297642248421643938006258169038521616922161) (852153075886601102370830306188209804349565400625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (852153075886601102370830306188209804349565400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (852153075886601102370830306188209804349565400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (370297642248421643938006258169038521616922161 : Int) * 852153075886601102370830306188209804349565400625 = (370297642248421643938006258169038521616922161 : Int) * 852153075886601102370830306188209804349565400625 := rfl
  have hBridge19 : (q11EdgeS002G032082F02LogP1 * (q11EdgeS002G032082F02LogY ^ 2)) = q11EdgeS002G032082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F02LogY ^ 2) 1 q11EdgeS002G032082F02LogP1 q11EdgeS002G032082F02LogP2 q11EdgeS002G032082F02LogP1_exact hBridge19
theorem q11EdgeS002G032082F02LogP3_exact : (q11EdgeS002G032082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G032082F02LogP3 := by
  have hBridge1 : q11EdgeS002G032082F02LogP3 = N3.frac (7125681724137213856941503066554004275484485660252184087283034236841) (786640720463618722048315779372837860079484139771367377017959380854515625) := rfl
  have hBridge2 : q11EdgeS002G032082F02LogP2 = N3.frac (370297642248421643938006258169038521616922161) (852153075886601102370830306188209804349565400625) := rfl
  have hBridge3 : q11EdgeS002G032082F02LogY = N3.frac (-138719570891) (960792056885) := rfl
  have hInt4 : (960792056885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960792056885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923121376573309075903225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138719570891 : Int) * (-138719570891 : Int) * (923121376573309075903225 : Int) = (19243119348183174533881 : Int) * 960792056885 * 960792056885 := rfl
  have hBridge8 : (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogY) = N3.frac (19243119348183174533881) (923121376573309075903225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F02LogY ^ 2) = (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogY) := pow_two q11EdgeS002G032082F02LogY
  have hBridge10 : (q11EdgeS002G032082F02LogY ^ 2) = N3.frac (19243119348183174533881) (923121376573309075903225) := hBridge9.trans hBridge8
  have hInt11 : (852153075886601102370830306188209804349565400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (923121376573309075903225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (786640720463618722048315779372837860079484139771367377017959380854515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (370297642248421643938006258169038521616922161 : Int) * (19243119348183174533881 : Int) * (786640720463618722048315779372837860079484139771367377017959380854515625 : Int) = (7125681724137213856941503066554004275484485660252184087283034236841 : Int) * 852153075886601102370830306188209804349565400625 * 923121376573309075903225 := rfl
  have hBridge15 : (q11EdgeS002G032082F02LogP2 * (q11EdgeS002G032082F02LogY ^ 2)) = N3.frac (7125681724137213856941503066554004275484485660252184087283034236841) (786640720463618722048315779372837860079484139771367377017959380854515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (786640720463618722048315779372837860079484139771367377017959380854515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (786640720463618722048315779372837860079484139771367377017959380854515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7125681724137213856941503066554004275484485660252184087283034236841 : Int) * 786640720463618722048315779372837860079484139771367377017959380854515625 = (7125681724137213856941503066554004275484485660252184087283034236841 : Int) * 786640720463618722048315779372837860079484139771367377017959380854515625 := rfl
  have hBridge19 : (q11EdgeS002G032082F02LogP2 * (q11EdgeS002G032082F02LogY ^ 2)) = q11EdgeS002G032082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F02LogY ^ 2) 2 q11EdgeS002G032082F02LogP2 q11EdgeS002G032082F02LogP3 q11EdgeS002G032082F02LogP2_exact hBridge19
theorem q11EdgeS002G032082F02LogP4_exact : (q11EdgeS002G032082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G032082F02LogP4 := by
  have hBridge1 : q11EdgeS002G032082F02LogP4 = N3.frac (137120343854740062005727936339337965400949789936703309945517599224201736715720714732909921) (726164864742995337153447186168120547423704641987100933294114844914864369695821424314116750390625) := rfl
  have hBridge2 : q11EdgeS002G032082F02LogP3 = N3.frac (7125681724137213856941503066554004275484485660252184087283034236841) (786640720463618722048315779372837860079484139771367377017959380854515625) := rfl
  have hBridge3 : q11EdgeS002G032082F02LogY = N3.frac (-138719570891) (960792056885) := rfl
  have hInt4 : (960792056885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960792056885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923121376573309075903225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138719570891 : Int) * (-138719570891 : Int) * (923121376573309075903225 : Int) = (19243119348183174533881 : Int) * 960792056885 * 960792056885 := rfl
  have hBridge8 : (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogY) = N3.frac (19243119348183174533881) (923121376573309075903225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F02LogY ^ 2) = (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogY) := pow_two q11EdgeS002G032082F02LogY
  have hBridge10 : (q11EdgeS002G032082F02LogY ^ 2) = N3.frac (19243119348183174533881) (923121376573309075903225) := hBridge9.trans hBridge8
  have hInt11 : (786640720463618722048315779372837860079484139771367377017959380854515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (923121376573309075903225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (726164864742995337153447186168120547423704641987100933294114844914864369695821424314116750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7125681724137213856941503066554004275484485660252184087283034236841 : Int) * (19243119348183174533881 : Int) * (726164864742995337153447186168120547423704641987100933294114844914864369695821424314116750390625 : Int) = (137120343854740062005727936339337965400949789936703309945517599224201736715720714732909921 : Int) * 786640720463618722048315779372837860079484139771367377017959380854515625 * 923121376573309075903225 := rfl
  have hBridge15 : (q11EdgeS002G032082F02LogP3 * (q11EdgeS002G032082F02LogY ^ 2)) = N3.frac (137120343854740062005727936339337965400949789936703309945517599224201736715720714732909921) (726164864742995337153447186168120547423704641987100933294114844914864369695821424314116750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (726164864742995337153447186168120547423704641987100933294114844914864369695821424314116750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (726164864742995337153447186168120547423704641987100933294114844914864369695821424314116750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137120343854740062005727936339337965400949789936703309945517599224201736715720714732909921 : Int) * 726164864742995337153447186168120547423704641987100933294114844914864369695821424314116750390625 = (137120343854740062005727936339337965400949789936703309945517599224201736715720714732909921 : Int) * 726164864742995337153447186168120547423704641987100933294114844914864369695821424314116750390625 := rfl
  have hBridge19 : (q11EdgeS002G032082F02LogP3 * (q11EdgeS002G032082F02LogY ^ 2)) = q11EdgeS002G032082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F02LogY ^ 2) 3 q11EdgeS002G032082F02LogP3 q11EdgeS002G032082F02LogP4 q11EdgeS002G032082F02LogP3_exact hBridge19
theorem q11EdgeS002G032082F02LogP5_exact : (q11EdgeS002G032082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G032082F02LogP5 := by
  have hBridge1 : q11EdgeS002G032082F02LogP5 = N3.frac (2638623141860678343764337392225942948209029753563957041994571032798806287392662581778460378862428452189935533401) (670338309560724649553871119069091509835463804387398410610954131597121124963465601002125093302459377084573209293447265625) := rfl
  have hBridge2 : q11EdgeS002G032082F02LogP4 = N3.frac (137120343854740062005727936339337965400949789936703309945517599224201736715720714732909921) (726164864742995337153447186168120547423704641987100933294114844914864369695821424314116750390625) := rfl
  have hBridge3 : q11EdgeS002G032082F02LogY = N3.frac (-138719570891) (960792056885) := rfl
  have hInt4 : (960792056885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960792056885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923121376573309075903225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138719570891 : Int) * (-138719570891 : Int) * (923121376573309075903225 : Int) = (19243119348183174533881 : Int) * 960792056885 * 960792056885 := rfl
  have hBridge8 : (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogY) = N3.frac (19243119348183174533881) (923121376573309075903225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F02LogY ^ 2) = (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogY) := pow_two q11EdgeS002G032082F02LogY
  have hBridge10 : (q11EdgeS002G032082F02LogY ^ 2) = N3.frac (19243119348183174533881) (923121376573309075903225) := hBridge9.trans hBridge8
  have hInt11 : (726164864742995337153447186168120547423704641987100933294114844914864369695821424314116750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (923121376573309075903225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (670338309560724649553871119069091509835463804387398410610954131597121124963465601002125093302459377084573209293447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137120343854740062005727936339337965400949789936703309945517599224201736715720714732909921 : Int) * (19243119348183174533881 : Int) * (670338309560724649553871119069091509835463804387398410610954131597121124963465601002125093302459377084573209293447265625 : Int) = (2638623141860678343764337392225942948209029753563957041994571032798806287392662581778460378862428452189935533401 : Int) * 726164864742995337153447186168120547423704641987100933294114844914864369695821424314116750390625 * 923121376573309075903225 := rfl
  have hBridge15 : (q11EdgeS002G032082F02LogP4 * (q11EdgeS002G032082F02LogY ^ 2)) = N3.frac (2638623141860678343764337392225942948209029753563957041994571032798806287392662581778460378862428452189935533401) (670338309560724649553871119069091509835463804387398410610954131597121124963465601002125093302459377084573209293447265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (670338309560724649553871119069091509835463804387398410610954131597121124963465601002125093302459377084573209293447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (670338309560724649553871119069091509835463804387398410610954131597121124963465601002125093302459377084573209293447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2638623141860678343764337392225942948209029753563957041994571032798806287392662581778460378862428452189935533401 : Int) * 670338309560724649553871119069091509835463804387398410610954131597121124963465601002125093302459377084573209293447265625 = (2638623141860678343764337392225942948209029753563957041994571032798806287392662581778460378862428452189935533401 : Int) * 670338309560724649553871119069091509835463804387398410610954131597121124963465601002125093302459377084573209293447265625 := rfl
  have hBridge19 : (q11EdgeS002G032082F02LogP4 * (q11EdgeS002G032082F02LogY ^ 2)) = q11EdgeS002G032082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F02LogY ^ 2) 4 q11EdgeS002G032082F02LogP4 q11EdgeS002G032082F02LogP5 q11EdgeS002G032082F02LogP4_exact hBridge19
theorem q11EdgeS002G032082F02LogP6_exact : (q11EdgeS002G032082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G032082F02LogP6 := by
  have hBridge1 : q11EdgeS002G032082F02LogP6 = N3.frac (50775340033703096721394065519404411118957148571688141659110916481900314951695259905203086261375786702505793430415087077558167281659281) (618803623091521130850076318380134129165241836819593392723854097794463757992395145653322295653468312099080207435249761884208792380821953369140625) := rfl
  have hBridge2 : q11EdgeS002G032082F02LogP5 = N3.frac (2638623141860678343764337392225942948209029753563957041994571032798806287392662581778460378862428452189935533401) (670338309560724649553871119069091509835463804387398410610954131597121124963465601002125093302459377084573209293447265625) := rfl
  have hBridge3 : q11EdgeS002G032082F02LogY = N3.frac (-138719570891) (960792056885) := rfl
  have hInt4 : (960792056885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960792056885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923121376573309075903225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138719570891 : Int) * (-138719570891 : Int) * (923121376573309075903225 : Int) = (19243119348183174533881 : Int) * 960792056885 * 960792056885 := rfl
  have hBridge8 : (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogY) = N3.frac (19243119348183174533881) (923121376573309075903225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F02LogY ^ 2) = (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogY) := pow_two q11EdgeS002G032082F02LogY
  have hBridge10 : (q11EdgeS002G032082F02LogY ^ 2) = N3.frac (19243119348183174533881) (923121376573309075903225) := hBridge9.trans hBridge8
  have hInt11 : (670338309560724649553871119069091509835463804387398410610954131597121124963465601002125093302459377084573209293447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (923121376573309075903225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (618803623091521130850076318380134129165241836819593392723854097794463757992395145653322295653468312099080207435249761884208792380821953369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2638623141860678343764337392225942948209029753563957041994571032798806287392662581778460378862428452189935533401 : Int) * (19243119348183174533881 : Int) * (618803623091521130850076318380134129165241836819593392723854097794463757992395145653322295653468312099080207435249761884208792380821953369140625 : Int) = (50775340033703096721394065519404411118957148571688141659110916481900314951695259905203086261375786702505793430415087077558167281659281 : Int) * 670338309560724649553871119069091509835463804387398410610954131597121124963465601002125093302459377084573209293447265625 * 923121376573309075903225 := rfl
  have hBridge15 : (q11EdgeS002G032082F02LogP5 * (q11EdgeS002G032082F02LogY ^ 2)) = N3.frac (50775340033703096721394065519404411118957148571688141659110916481900314951695259905203086261375786702505793430415087077558167281659281) (618803623091521130850076318380134129165241836819593392723854097794463757992395145653322295653468312099080207435249761884208792380821953369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (618803623091521130850076318380134129165241836819593392723854097794463757992395145653322295653468312099080207435249761884208792380821953369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (618803623091521130850076318380134129165241836819593392723854097794463757992395145653322295653468312099080207435249761884208792380821953369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50775340033703096721394065519404411118957148571688141659110916481900314951695259905203086261375786702505793430415087077558167281659281 : Int) * 618803623091521130850076318380134129165241836819593392723854097794463757992395145653322295653468312099080207435249761884208792380821953369140625 = (50775340033703096721394065519404411118957148571688141659110916481900314951695259905203086261375786702505793430415087077558167281659281 : Int) * 618803623091521130850076318380134129165241836819593392723854097794463757992395145653322295653468312099080207435249761884208792380821953369140625 := rfl
  have hBridge19 : (q11EdgeS002G032082F02LogP5 * (q11EdgeS002G032082F02LogY ^ 2)) = q11EdgeS002G032082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F02LogY ^ 2) 5 q11EdgeS002G032082F02LogP5 q11EdgeS002G032082F02LogP6 q11EdgeS002G032082F02LogP5_exact hBridge19
def q11EdgeS002G032082F02LogPositive : QI := ⟨((3490886846047 : Rat) / 1099511627776), ((1745443423051 : Rat) / 549755813888)⟩
theorem q11EdgeS002G032082F02LogPositive_exact : logPos q11EdgeS002G032082F02LogArgument q11EdgeS002G032082F02LogK = q11EdgeS002G032082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G032082F02LogArgument q11EdgeS002G032082F02LogK q11EdgeS002G032082F02LogDown q11EdgeS002G032082F02LogUp q11EdgeS002G032082F02LogY q11EdgeS002G032082F02LogH0 q11EdgeS002G032082F02LogP6 q11EdgeS002G032082F02LogPositive
    q11EdgeS002G032082F02LogDown_exact q11EdgeS002G032082F02LogUp_exact q11EdgeS002G032082F02LogY_exact q11EdgeS002G032082F02LogH0_exact q11EdgeS002G032082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082F02LogDown = N3.frac (411036242997) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G032082F02LogUp = N3.frac (822072485995) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G032082F02LogY = N3.frac (-138719570891) (960792056885) := rfl
  have hBridge7 : q11EdgeS002G032082F02LogH0 = N3.frac (42528486542537506101437698694730603164584290847049902391353257749607474693447183826449948905587786565903292900297081111508) (42231313502325652921893880501352765119634219676406099868490110290618630872698332863133880878054940756328112185487177734375) := rfl
  have hBridge8 : q11EdgeS002G032082F02LogP6 = N3.frac (50775340033703096721394065519404411118957148571688141659110916481900314951695259905203086261375786702505793430415087077558167281659281) (618803623091521130850076318380134129165241836819593392723854097794463757992395145653322295653468312099080207435249761884208792380821953369140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (411036242997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411036242996 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G032082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (960792056885 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 960792056884 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-138719570891 : Int) * 1 < (0 : Int) * 960792056885 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138719570890 rfl
  have hBridge16 : q11EdgeS002G032082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G032082F02LogY) = N3.frac (138719570891) (960792056885) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-138719570891) (960792056885))
  have hInt18 : (960792056885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (42231313502325652921893880501352765119634219676406099868490110290618630872698332863133880878054940756328112185487177734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40575510564854737301927031696589118224275645021726155797207341065403979475282393821680792595958976387309304486643258141203730419921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-138719570891 : Int) * (42528486542537506101437698694730603164584290847049902391353257749607474693447183826449948905587786565903292900297081111508 : Int) * (40575510564854737301927031696589118224275645021726155797207341065403979475282393821680792595958976387309304486643258141203730419921875 : Int) = (-5899533403824471064664731881103580073836739474702301372991958663820469213161135109977532328072012824552599282933097938208211081913628 : Int) * 960792056885 * 42231313502325652921893880501352765119634219676406099868490110290618630872698332863133880878054940756328112185487177734375 := rfl
  have hBridge22 : (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogH0) = N3.frac (-5899533403824471064664731881103580073836739474702301372991958663820469213161135109977532328072012824552599282933097938208211081913628) (40575510564854737301927031696589118224275645021726155797207341065403979475282393821680792595958976387309304486643258141203730419921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40575510564854737301927031696589118224275645021726155797207341065403979475282393821680792595958976387309304486643258141203730419921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40575510564854737301927031696589118224275645021726155797207341065403979475282393821680792595958976387309304486643258141203730419921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5899533403824471064664731881103580073836739474702301372991958663820469213161135109977532328072012824552599282933097938208211081913628 : Int) * (40575510564854737301927031696589118224275645021726155797207341065403979475282393821680792595958976387309304486643258141203730419921875 : Int) = (-11799066807648942129329463762207160147673478949404602745983917327640938426322270219955064656144025649105198565866195876416422163827256 : Int) * 1 * 40575510564854737301927031696589118224275645021726155797207341065403979475282393821680792595958976387309304486643258141203730419921875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogH0)) = N3.frac (-11799066807648942129329463762207160147673478949404602745983917327640938426322270219955064656144025649105198565866195876416422163827256) (40575510564854737301927031696589118224275645021726155797207341065403979475282393821680792595958976387309304486643258141203730419921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (960792056885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (618803623091521130850076318380134129165241836819593392723854097794463757992395145653322295653468312099080207435249761884208792380821953369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (594541605837992869912886054495677201282860972446352662464507371424578776007100190179944695574725914765844404418306089174435438832371840804500176778564453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (138719570891 : Int) * (50775340033703096721394065519404411118957148571688141659110916481900314951695259905203086261375786702505793430415087077558167281659281 : Int) * (594541605837992869912886054495677201282860972446352662464507371424578776007100190179944695574725914765844404418306089174435438832371840804500176778564453125 : Int) = (7043533381319907054889653748165718944314284805281512562425087134942951058336917847048489464386906598669147539108667747411268201404171394787589371 : Int) * 960792056885 * 618803623091521130850076318380134129165241836819593392723854097794463757992395145653322295653468312099080207435249761884208792380821953369140625 := rfl
  have hBridge32 : ((-q11EdgeS002G032082F02LogY) * q11EdgeS002G032082F02LogP6) = N3.frac (7043533381319907054889653748165718944314284805281512562425087134942951058336917847048489464386906598669147539108667747411268201404171394787589371) (594541605837992869912886054495677201282860972446352662464507371424578776007100190179944695574725914765844404418306089174435438832371840804500176778564453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (960792056885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (960792056885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (923121376573309075903225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-138719570891 : Int) * (-138719570891 : Int) * (923121376573309075903225 : Int) = (19243119348183174533881 : Int) * 960792056885 * 960792056885 := rfl
  have hBridge37 : (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogY) = N3.frac (19243119348183174533881) (923121376573309075903225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G032082F02LogY ^ 2) = (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogY) := pow_two q11EdgeS002G032082F02LogY
  have hBridge39 : (q11EdgeS002G032082F02LogY ^ 2) = N3.frac (19243119348183174533881) (923121376573309075903225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (923121376573309075903225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (923121376573309075903225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 923121376573309075903225 - (19243119348183174533881 : Int) * 1) * (923121376573309075903225 : Int) = (903878257225125901369344 : Int) * 1 * 923121376573309075903225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G032082F02LogY ^ 2)) = N3.frac (903878257225125901369344) (923121376573309075903225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (594541605837992869912886054495677201282860972446352662464507371424578776007100190179944695574725914765844404418306089174435438832371840804500176778564453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (923121376573309075903225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (582147964688580695239570653879001034392354390028081758295068986409824971379510217415038526283735350026977067270825274008024784837868333673375334400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (903878257225125901369344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (7043533381319907054889653748165718944314284805281512562425087134942951058336917847048489464386906598669147539108667747411268201404171394787589371 : Int) * 923121376573309075903225 * (582147964688580695239570653879001034392354390028081758295068986409824971379510217415038526283735350026977067270825274008024784837868333673375334400000000000 : Int) = (7043533381319907054889653748165718944314284805281512562425087134942951058336917847048489464386906598669147539108667747411268201404171394787589371 : Int) * 594541605837992869912886054495677201282860972446352662464507371424578776007100190179944695574725914765844404418306089174435438832371840804500176778564453125 * (903878257225125901369344 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G032082F02LogY) * q11EdgeS002G032082F02LogP6) / ((1 : Rat) - (q11EdgeS002G032082F02LogY ^ 2))) = N3.frac (7043533381319907054889653748165718944314284805281512562425087134942951058336917847048489464386906598669147539108667747411268201404171394787589371) (582147964688580695239570653879001034392354390028081758295068986409824971379510217415038526283735350026977067270825274008024784837868333673375334400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (582147964688580695239570653879001034392354390028081758295068986409824971379510217415038526283735350026977067270825274008024784837868333673375334400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (291073982344290347619785326939500517196177195014040879147534493204912485689755108707519263141867675013488533635412637004012392418934166836687667200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (7043533381319907054889653748165718944314284805281512562425087134942951058336917847048489464386906598669147539108667747411268201404171394787589371 : Int) * (291073982344290347619785326939500517196177195014040879147534493204912485689755108707519263141867675013488533635412637004012392418934166836687667200000000000 : Int) = (7043533381319907054889653748165718944314284805281512562425087134942951058336917847048489464386906598669147539108667747411268201404171394787589371 : Int) * 1 * 582147964688580695239570653879001034392354390028081758295068986409824971379510217415038526283735350026977067270825274008024784837868333673375334400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G032082F02LogY) * q11EdgeS002G032082F02LogP6) / ((1 : Rat) - (q11EdgeS002G032082F02LogY ^ 2)))) = N3.frac (7043533381319907054889653748165718944314284805281512562425087134942951058336917847048489464386906598669147539108667747411268201404171394787589371) (291073982344290347619785326939500517196177195014040879147534493204912485689755108707519263141867675013488533635412637004012392418934166836687667200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G032082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G032082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G032082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G032082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((822072485995 : Int) * 549755813888 - (411036242997 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G032082F02LogUp - q11EdgeS002G032082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (822072485994 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (411036242997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (822072485994 : Int) = (1 : Int) * 1099511627776 * (411036242997 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G032082F02LogUp - q11EdgeS002G032082F02LogDown) / q11EdgeS002G032082F02LogDown) = N3.frac (1) (822072485994) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (40575510564854737301927031696589118224275645021726155797207341065403979475282393821680792595958976387309304486643258141203730419921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (291073982344290347619785326939500517196177195014040879147534493204912485689755108707519263141867675013488533635412637004012392418934166836687667200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1222510725846019460003098373145902172223944219058971692419644871460632439896971456571580905195844235056651841268733075416852048159523500714088202240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-11799066807648942129329463762207160147673478949404602745983917327640938426322270219955064656144025649105198565866195876416422163827256 : Int) * 291073982344290347619785326939500517196177195014040879147534493204912485689755108707519263141867675013488533635412637004012392418934166836687667200000000000 - (7043533381319907054889653748165718944314284805281512562425087134942951058336917847048489464386906598669147539108667747411268201404171394787589371 : Int) * 40575510564854737301927031696589118224275645021726155797207341065403979475282393821680792595958976387309304486643258141203730419921875) * (1222510725846019460003098373145902172223944219058971692419644871460632439896971456571580905195844235056651841268733075416852048159523500714088202240000000000 : Int) = (-355497331462268027872918963087033723219888182852751658771812851427711581404622359640599335673676686651200436038904203139706695300739477878561507959250210027 : Int) * 40575510564854737301927031696589118224275645021726155797207341065403979475282393821680792595958976387309304486643258141203730419921875 * 291073982344290347619785326939500517196177195014040879147534493204912485689755108707519263141867675013488533635412637004012392418934166836687667200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082F02LogY) * q11EdgeS002G032082F02LogP6) / ((1 : Rat) - (q11EdgeS002G032082F02LogY ^ 2))))) = N3.frac (-355497331462268027872918963087033723219888182852751658771812851427711581404622359640599335673676686651200436038904203139706695300739477878561507959250210027) (1222510725846019460003098373145902172223944219058971692419644871460632439896971456571580905195844235056651841268733075416852048159523500714088202240000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G032082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1222510725846019460003098373145902172223944219058971692419644871460632439896971456571580905195844235056651841268733075416852048159523500714088202240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (11938581307090033789092757550252950900624455264247770433785594447857738670868861880581844777303166357975115637389971439617695782807846686661017600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-355497331462268027872918963087033723219888182852751658771812851427711581404622359640599335673676686651200436038904203139706695300739477878561507959250210027 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1222510725846019460003098373145902172223944219058971692419644871460632439896971456571580905195844235056651841268733075416852048159523500714088202240000000000) * (11938581307090033789092757550252950900624455264247770433785594447857738670868861880581844777303166357975115637389971439617695782807846686661017600000000000000000000 : Int) = (37904316236914406445368030352563537544863044084913428676917284270049792061008877345096740395254027826526915038612388015294946013707091086463891310776795900825491821 : Int) * 1222510725846019460003098373145902172223944219058971692419644871460632439896971456571580905195844235056651841268733075416852048159523500714088202240000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082F02LogY) * q11EdgeS002G032082F02LogP6) / ((1 : Rat) - (q11EdgeS002G032082F02LogY ^ 2))))) + ((q11EdgeS002G032082F02LogK : Rat) * L2.lo)) = N3.frac (37904316236914406445368030352563537544863044084913428676917284270049792061008877345096740395254027826526915038612388015294946013707091086463891310776795900825491821) (11938581307090033789092757550252950900624455264247770433785594447857738670868861880581844777303166357975115637389971439617695782807846686661017600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (40575510564854737301927031696589118224275645021726155797207341065403979475282393821680792595958976387309304486643258141203730419921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (291073982344290347619785326939500517196177195014040879147534493204912485689755108707519263141867675013488533635412637004012392418934166836687667200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6112553629230097300015491865729510861119721095294858462098224357303162199484857282857904525979221175283259206343665377084260240797617503570441011200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-11799066807648942129329463762207160147673478949404602745983917327640938426322270219955064656144025649105198565866195876416422163827256 : Int) * 291073982344290347619785326939500517196177195014040879147534493204912485689755108707519263141867675013488533635412637004012392418934166836687667200000000000 + (7043533381319907054889653748165718944314284805281512562425087134942951058336917847048489464386906598669147539108667747411268201404171394787589371 : Int) * 40575510564854737301927031696589118224275645021726155797207341065403979475282393821680792595958976387309304486643258141203730419921875) * (6112553629230097300015491865729510861119721095294858462098224357303162199484857282857904525979221175283259206343665377084260240797617503570441011200000000000 : Int) = (-1777486657015511737349158719129803158676480718602558332037240729516704247355507853752846128792346875751752103050416819055969431112424124933832341215172296553 : Int) * 40575510564854737301927031696589118224275645021726155797207341065403979475282393821680792595958976387309304486643258141203730419921875 * 291073982344290347619785326939500517196177195014040879147534493204912485689755108707519263141867675013488533635412637004012392418934166836687667200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082F02LogY) * q11EdgeS002G032082F02LogP6) / ((1 : Rat) - (q11EdgeS002G032082F02LogY ^ 2))))) = N3.frac (-1777486657015511737349158719129803158676480718602558332037240729516704247355507853752846128792346875751752103050416819055969431112424124933832341215172296553) (6112553629230097300015491865729510861119721095294858462098224357303162199484857282857904525979221175283259206343665377084260240797617503570441011200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6112553629230097300015491865729510861119721095294858462098224357303162199484857282857904525979221175283259206343665377084260240797617503570441011200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (822072485994 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6112553629230097300015491865729510861119721095294858462098224357303162199484857282857904525979221175283259206343665377084260240797617503570441011200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1777486657015511737349158719129803158676480718602558332037240729516704247355507853752846128792346875751752103050416819055969431112424124933832341215172296553 : Int) * 822072485994 + (1 : Int) * 6112553629230097300015491865729510861119721095294858462098224357303162199484857282857904525979221175283259206343665377084260240797617503570441011200000000000) * (6112553629230097300015491865729510861119721095294858462098224357303162199484857282857904525979221175283259206343665377084260240797617503570441011200000000000 : Int) = (-1777486657008076196404324432891832049176098610548254695187848983442387176933874663827530155594321853460509319249195285521819506310915611985490376415172296553 : Int) * 6112553629230097300015491865729510861119721095294858462098224357303162199484857282857904525979221175283259206343665377084260240797617503570441011200000000000 * 822072485994 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082F02LogY) * q11EdgeS002G032082F02LogP6) / ((1 : Rat) - (q11EdgeS002G032082F02LogY ^ 2))))) + ((q11EdgeS002G032082F02LogUp - q11EdgeS002G032082F02LogDown) / q11EdgeS002G032082F02LogDown)) = N3.frac (-1777486657008076196404324432891832049176098610548254695187848983442387176933874663827530155594321853460509319249195285521819506310915611985490376415172296553) (6112553629230097300015491865729510861119721095294858462098224357303162199484857282857904525979221175283259206343665377084260240797617503570441011200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G032082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6112553629230097300015491865729510861119721095294858462098224357303162199484857282857904525979221175283259206343665377084260240797617503570441011200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (11938581307090033789092757550252950900624455264247770433785594447857738670868861880581844777303166357975115637389971439617695782807846686661017600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1777486657008076196404324432891832049176098610548254695187848983442387176933874663827530155594321853460509319249195285521819506310915611985490376415172296553 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 6112553629230097300015491865729510861119721095294858462098224357303162199484857282857904525979221175283259206343665377084260240797617503570441011200000000000) * (11938581307090033789092757550252950900624455264247770433785594447857738670868861880581844777303166357975115637389971439617695782807846686661017600000000000000000000 : Int) = (37904316237506718834022001350003941946080660809609036397575123877808864370383346595413112140901461158967896256532743163836216064926817852660646124419504574848640659 : Int) * 6112553629230097300015491865729510861119721095294858462098224357303162199484857282857904525979221175283259206343665377084260240797617503570441011200000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082F02LogY) * q11EdgeS002G032082F02LogP6) / ((1 : Rat) - (q11EdgeS002G032082F02LogY ^ 2))))) + ((q11EdgeS002G032082F02LogUp - q11EdgeS002G032082F02LogDown) / q11EdgeS002G032082F02LogDown)) + ((q11EdgeS002G032082F02LogK : Rat) * L2.hi)) = N3.frac (37904316237506718834022001350003941946080660809609036397575123877808864370383346595413112140901461158967896256532743163836216064926817852660646124419504574848640659) (11938581307090033789092757550252950900624455264247770433785594447857738670868861880581844777303166357975115637389971439617695782807846686661017600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (11938581307090033789092757550252950900624455264247770433785594447857738670868861880581844777303166357975115637389971439617695782807846686661017600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3490886846047 : Int) * 11938581307090033789092757550252950900624455264247770433785594447857738670868861880581844777303166357975115637389971439617695782807846686661017600000000000000000000 ≤ (37904316236914406445368030352563537544863044084913428676917284270049792061008877345096740395254027826526915038612388015294946013707091086463891310776795900825491821 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2827076858791874205540463881603468582267039049110372766631089079245583048825056288680262826700514061973133181033941581509482710214699871779724726360774223484420096 rfl
  have hInt115 : (37904316236914406445368030352563537544863044084913428676917284270049792061008877345096740395254027826526915038612388015294946013707091086463891310776795900825491821 : Int) * 1099511627776 < ((3490886846047 : Int)+1) * 11938581307090033789092757550252950900624455264247770433785594447857738670868861880581844777303166357975115637389971439617695782807846686661017600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9111504448298159583552293668649482318357416215137397667154505368612155622043805591901581950602652296001982456356029858108213072593146814881292873639225776515579903 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082F02LogY) * q11EdgeS002G032082F02LogP6) / ((1 : Rat) - (q11EdgeS002G032082F02LogY ^ 2))))) + ((q11EdgeS002G032082F02LogK : Rat) * L2.lo))) = N3.frac (3490886846047) 1099511627776 := root129_rdn_cert (3490886846047 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (11938581307090033789092757550252950900624455264247770433785594447857738670868861880581844777303166357975115637389971439617695782807846686661017600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3490886846102 : Int)-1) * 11938581307090033789092757550252950900624455264247770433785594447857738670868861880581844777303166357975115637389971439617695782807846686661017600000000000000000000 < (37904316237506718834022001350003941946080660809609036397575123877808864370383346595413112140901461158967896256532743163836216064926817852660646124419504574848640659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9398044876748454596524928902440481325895757837785098004911943406937844573318815776404711200952937097569559658609589773154581381541436629142920575307719797987344383 rfl
  have hInt119 : (37904316237506718834022001350003941946080660809609036397575123877808864370383346595413112140901461158967896256532743163836216064926817852660646124419504574848640659 : Int) * 1099511627776 ≤ (3490886846102 : Int) * 11938581307090033789092757550252950900624455264247770433785594447857738670868861880581844777303166357975115637389971439617695782807846686661017600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2540536430341579192567828647812469574728697426462672428873651040919894097550046104177133576350229260405555978780381666463114401266410057518097024692280202012655616 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082F02LogY) * q11EdgeS002G032082F02LogP6) / ((1 : Rat) - (q11EdgeS002G032082F02LogY ^ 2))))) + ((q11EdgeS002G032082F02LogUp - q11EdgeS002G032082F02LogDown) / q11EdgeS002G032082F02LogDown)) + ((q11EdgeS002G032082F02LogK : Rat) * L2.hi))) = N3.frac (3490886846102) 1099511627776 := root129_rup_cert (3490886846102 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G032082F02LogPositive.lo = N3.frac (3490886846047) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G032082F02LogPositive.hi = N3.frac (1745443423051) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3490886846047 : Int) * 1099511627776 = (3490886846047 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082F02LogY) * q11EdgeS002G032082F02LogP6) / ((1 : Rat) - (q11EdgeS002G032082F02LogY ^ 2))))) + ((q11EdgeS002G032082F02LogK : Rat) * L2.lo))) = q11EdgeS002G032082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3490886846102 : Int) * 549755813888 = (1745443423051 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G032082F02LogY * q11EdgeS002G032082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082F02LogY) * q11EdgeS002G032082F02LogP6) / ((1 : Rat) - (q11EdgeS002G032082F02LogY ^ 2))))) + ((q11EdgeS002G032082F02LogUp - q11EdgeS002G032082F02LogDown) / q11EdgeS002G032082F02LogDown)) + ((q11EdgeS002G032082F02LogK : Rat) * L2.hi))) = q11EdgeS002G032082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G032082F02LogValue : QI := ⟨((3490886846047 : Rat) / 1099511627776), ((1745443423051 : Rat) / 549755813888)⟩
theorem q11EdgeS002G032082F02LogValue_exact : logI q11EdgeS002G032082F02LogArgument = q11EdgeS002G032082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G032082F02LogArgument q11EdgeS002G032082F02LogK q11EdgeS002G032082F02LogPositive q11EdgeS002G032082F02LogValue q11EdgeS002G032082F02LogK_exact q11EdgeS002G032082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082F02LogArgument = N3.frac (607121006332095100104499698265131829831448681) (25375522585510466609490674353897242025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25375522585510466609490674353897242025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25375522585510466609490674353897242024999999 rfl
  have hInt7 : (0 : Int) * 25375522585510466609490674353897242025000000 < (607121006332095100104499698265131829831448681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 607121006332095100104499698265131829831448680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G032082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G032082F02LogPositive.lo = N3.frac (3490886846047) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G032082F02LogPositive.hi = N3.frac (1745443423051) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G032082F02LogValue.lo = N3.frac (3490886846047) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G032082F02LogValue.hi = N3.frac (1745443423051) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3490886846047 : Int) * 1099511627776 = (3490886846047 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G032082F02LogPositive.lo = q11EdgeS002G032082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1745443423051 : Int) * 549755813888 = (1745443423051 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G032082F02LogPositive.hi = q11EdgeS002G032082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G032082F02AtanMagnitude : Rat := ((24619911400457134258541 : Rat) / 990438774350000000000)
def q11EdgeS002G032082F02AtanReduced : Rat := ((990438774350000000000 : Rat) / 24619911400457134258541)
def q11EdgeS002G032082F02AtanRatio : Rat := ((990438774350000000000 : Rat) / 24619911400457134258541)
def q11EdgeS002G032082F02AtanDown : Rat := ((44232447927 : Rat) / 1099511627776)
def q11EdgeS002G032082F02AtanUp : Rat := ((5529055991 : Rat) / 137438953472)
def q11EdgeS002G032082F02AtanIndex : Nat := 0
theorem q11EdgeS002G032082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G032082F02AtanArgument = q11EdgeS002G032082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G032082F02AtanArgument = N3.frac (24619911400457134258541) (990438774350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt5 : (0 : Int) * 990438774350000000000 ≤ (24619911400457134258541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24619911400457134258541 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G032082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G032082F02AtanMagnitude = N3.frac (24619911400457134258541) (990438774350000000000) := rfl
  have hInt8 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24619911400457134258541 : Int) * 990438774350000000000 = (24619911400457134258541 : Int) * 990438774350000000000 := rfl
  have hBridge11 : q11EdgeS002G032082F02AtanArgument = q11EdgeS002G032082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G032082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G032082F02AtanMagnitude = q11EdgeS002G032082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G032082F02AtanMagnitude = N3.frac (24619911400457134258541) (990438774350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt5 : (1 : Int) * 990438774350000000000 < (24619911400457134258541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23629472626107134258540 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G032082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24619911400457134258541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24619911400457134258541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 990438774350000000000 * (24619911400457134258541 : Int) = (990438774350000000000 : Int) * 1 * (24619911400457134258541 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G032082F02AtanMagnitude) = N3.frac (990438774350000000000) (24619911400457134258541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G032082F02AtanReduced = N3.frac (990438774350000000000) (24619911400457134258541) := rfl
  have hInt14 : (24619911400457134258541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24619911400457134258541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (990438774350000000000 : Int) * 24619911400457134258541 = (990438774350000000000 : Int) * 24619911400457134258541 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G032082F02AtanMagnitude) = q11EdgeS002G032082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G032082F02AtanIndex_exact : atIdx q11EdgeS002G032082F02AtanReduced = q11EdgeS002G032082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G032082F02AtanReduced = N3.frac (990438774350000000000) (24619911400457134258541) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24619911400457134258541 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24619911400457134258540 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (990438774350000000000 : Int) * 8 < (1 : Int) * 24619911400457134258541 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16696401205657134258540 rfl
  have hBridge13 : q11EdgeS002G032082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G032082F02AtanIndex]
theorem q11EdgeS002G032082F02AtanRatio_exact : (q11EdgeS002G032082F02AtanReduced - (q11EdgeS002G032082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G032082F02AtanReduced * ((q11EdgeS002G032082F02AtanIndex : Rat) / 4)) = q11EdgeS002G032082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G032082F02AtanReduced = N3.frac (990438774350000000000) (24619911400457134258541) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G032082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G032082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G032082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G032082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24619911400457134258541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24619911400457134258541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((990438774350000000000 : Int) * 1 - (0 : Int) * 24619911400457134258541) * (24619911400457134258541 : Int) = (990438774350000000000 : Int) * 24619911400457134258541 * 1 := rfl
  have hBridge16 : (q11EdgeS002G032082F02AtanReduced - ((q11EdgeS002G032082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (990438774350000000000) (24619911400457134258541) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24619911400457134258541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (990438774350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24619911400457134258541 * 1 := rfl
  have hBridge22 : (q11EdgeS002G032082F02AtanReduced * ((q11EdgeS002G032082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G032082F02AtanReduced * ((q11EdgeS002G032082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24619911400457134258541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24619911400457134258541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (990438774350000000000 : Int) * 1 * (24619911400457134258541 : Int) = (990438774350000000000 : Int) * 24619911400457134258541 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G032082F02AtanReduced - ((q11EdgeS002G032082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G032082F02AtanReduced * ((q11EdgeS002G032082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (990438774350000000000) (24619911400457134258541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G032082F02AtanRatio = N3.frac (990438774350000000000) (24619911400457134258541) := rfl
  have hInt35 : (24619911400457134258541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24619911400457134258541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (990438774350000000000 : Int) * 24619911400457134258541 = (990438774350000000000 : Int) * 24619911400457134258541 := rfl
  have hBridge38 : ((q11EdgeS002G032082F02AtanReduced - ((q11EdgeS002G032082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G032082F02AtanReduced * ((q11EdgeS002G032082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G032082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G032082F02AtanDown_exact : rdn q11EdgeS002G032082F02AtanRatio = q11EdgeS002G032082F02AtanDown := by
  have hBridge1 : q11EdgeS002G032082F02AtanRatio = N3.frac (990438774350000000000) (24619911400457134258541) := rfl
  have hInt2 : 0 < (24619911400457134258541 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (44232447927 : Int) * 24619911400457134258541 ≤ (990438774350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9961021259037462505493 rfl
  have hInt4 : (990438774350000000000 : Int) * 1099511627776 < ((44232447927 : Int)+1) * 24619911400457134258541 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14658890141419671753047 rfl
  have hBridge5 : (rdn q11EdgeS002G032082F02AtanRatio) = N3.frac (44232447927) 1099511627776 := root129_rdn_cert (44232447927 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G032082F02AtanDown = N3.frac (44232447927) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44232447927 : Int) * 1099511627776 = (44232447927 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G032082F02AtanRatio) = q11EdgeS002G032082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G032082F02AtanUp_exact : rup q11EdgeS002G032082F02AtanRatio = q11EdgeS002G032082F02AtanUp := by
  have hBridge1 : q11EdgeS002G032082F02AtanRatio = N3.frac (990438774350000000000) (24619911400457134258541) := rfl
  have hInt2 : 0 < (24619911400457134258541 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((44232447928 : Int)-1) * 24619911400457134258541 < (990438774350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9961021259037462505492 rfl
  have hInt4 : (990438774350000000000 : Int) * 1099511627776 ≤ (44232447928 : Int) * 24619911400457134258541 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14658890141419671753048 rfl
  have hBridge5 : (rup q11EdgeS002G032082F02AtanRatio) = N3.frac (44232447928) 1099511627776 := root129_rup_cert (44232447928 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G032082F02AtanUp = N3.frac (5529055991) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44232447928 : Int) * 137438953472 = (5529055991 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G032082F02AtanRatio) = q11EdgeS002G032082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G032082F02AtanH0 : Rat := ((993630408126108044494434237931188252091029474673231499126299435663946587980290824319227280056625984743745969536940939519917 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G032082F02AtanH1 : Rat := ((821557397727764065284800185612342398817210792459876224901460261777178273736536068130436339870501801 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G032082F02AtanH2 : Rat := ((135890152390756356883102311592611817040255247374770140693910075099021174157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G032082F02AtanH3 : Rat := ((16056308566274865345342842484420659662825082167911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G032082F02AtanH4 : Rat := ((13280575430714388022391975 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G032082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G032082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G032082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G032082F02AtanP1 : Rat := ((1956509449614766597329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G032082F02AtanP2 : Rat := ((3827929226431876914585471292633476829934241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G032082F02AtanP3 : Rat := ((7489379703970510763541196640754298868601002339436643950396242289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G032082F02AtanP4 : Rat := ((14653042162571347602939380141463235393137276011357851912573169600682279294276384246081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G032082F02AtanP5 : Rat := ((28668815456674436592616756428024900021008098160133033358986492004873718554260663913582541927613557373317649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G032082F02AtanP6 : Rat := ((56090808350245415437958832193343373611788298637820363986147890950973757437088087395879604332280198828417064038609011051591959521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G032082F02AtanH6_exact : hsum (-q11EdgeS002G032082F02AtanDown ^ 2) 6 0 = q11EdgeS002G032082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G032082F02AtanDown = N3.frac (44232447927) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44232447927 : Int) * (44232447927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1956509449614766597329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanDown) = N3.frac (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F02AtanDown ^ 2) = (q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanDown) := pow_two q11EdgeS002G032082F02AtanDown
  have hBridge8 : (q11EdgeS002G032082F02AtanDown ^ 2) = N3.frac (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082F02AtanDown ^ 2)) = N3.frac (-1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G032082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G032082F02AtanH5_exact : hsum (-q11EdgeS002G032082F02AtanDown ^ 2) 5 1 = q11EdgeS002G032082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G032082F02AtanDown = N3.frac (44232447927) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44232447927 : Int) * (44232447927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1956509449614766597329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanDown) = N3.frac (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F02AtanDown ^ 2) = (q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanDown) := pow_two q11EdgeS002G032082F02AtanDown
  have hBridge8 : (q11EdgeS002G032082F02AtanDown ^ 2) = N3.frac (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082F02AtanDown ^ 2)) = N3.frac (-1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1956509449614766597329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G032082F02AtanDown ^ 2)) * q11EdgeS002G032082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G032082F02AtanDown ^ 2)) * q11EdgeS002G032082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G032082F02AtanDown ^ 2)) * q11EdgeS002G032082F02AtanH6)) = q11EdgeS002G032082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082F02AtanDown ^ 2) 5 0 q11EdgeS002G032082F02AtanH6 q11EdgeS002G032082F02AtanH5 q11EdgeS002G032082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9104999db84fd0f3 : q11EdgeS002G032082F02AtanH4 = N3.frac (13280575430714388022391975) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G032082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F02AtanH4_exact : hsum (-q11EdgeS002G032082F02AtanDown ^ 2) 4 2 = q11EdgeS002G032082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G032082F02AtanDown = N3.frac (44232447927) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44232447927 : Int) * (44232447927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1956509449614766597329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanDown) = N3.frac (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F02AtanDown ^ 2) = (q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanDown) := pow_two q11EdgeS002G032082F02AtanDown
  have hBridge8 : (q11EdgeS002G032082F02AtanDown ^ 2) = N3.frac (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082F02AtanDown ^ 2)) = N3.frac (-1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082F02AtanH4 = N3.frac (13280575430714388022391975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9104999db84fd0f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1956509449614766597329 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1956509449614766597329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G032082F02AtanDown ^ 2)) * q11EdgeS002G032082F02AtanH5) = N3.frac (-1956509449614766597329) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1956509449614766597329 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13280575430714388022391975 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G032082F02AtanDown ^ 2)) * q11EdgeS002G032082F02AtanH5)) = N3.frac (13280575430714388022391975) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13280575430714388022391975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13280575430714388022391975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G032082F02AtanDown ^ 2)) * q11EdgeS002G032082F02AtanH5)) = q11EdgeS002G032082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082F02AtanDown ^ 2) 4 1 q11EdgeS002G032082F02AtanH5 q11EdgeS002G032082F02AtanH4 q11EdgeS002G032082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_df9480ee5525bb3d : q11EdgeS002G032082F02AtanH3 = N3.frac (16056308566274865345342842484420659662825082167911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G032082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F02AtanH3_exact : hsum (-q11EdgeS002G032082F02AtanDown ^ 2) 3 3 = q11EdgeS002G032082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G032082F02AtanDown = N3.frac (44232447927) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44232447927 : Int) * (44232447927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1956509449614766597329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanDown) = N3.frac (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F02AtanDown ^ 2) = (q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanDown) := pow_two q11EdgeS002G032082F02AtanDown
  have hBridge8 : (q11EdgeS002G032082F02AtanDown ^ 2) = N3.frac (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082F02AtanDown ^ 2)) = N3.frac (-1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082F02AtanH3 = N3.frac (16056308566274865345342842484420659662825082167911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_df9480ee5525bb3d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082F02AtanH4 = N3.frac (13280575430714388022391975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9104999db84fd0f3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1956509449614766597329 : Int) * (13280575430714388022391975 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2887063480723822128241525065493364770025114975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082F02AtanDown ^ 2)) * q11EdgeS002G032082F02AtanH4) = N3.frac (-2887063480723822128241525065493364770025114975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2887063480723822128241525065493364770025114975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16056308566274865345342842484420659662825082167911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G032082F02AtanDown ^ 2)) * q11EdgeS002G032082F02AtanH4)) = N3.frac (16056308566274865345342842484420659662825082167911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16056308566274865345342842484420659662825082167911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16056308566274865345342842484420659662825082167911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G032082F02AtanDown ^ 2)) * q11EdgeS002G032082F02AtanH4)) = q11EdgeS002G032082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082F02AtanDown ^ 2) 3 2 q11EdgeS002G032082F02AtanH4 q11EdgeS002G032082F02AtanH3 q11EdgeS002G032082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3c7a0382e8300769 : q11EdgeS002G032082F02AtanH2 = N3.frac (135890152390756356883102311592611817040255247374770140693910075099021174157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G032082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F02AtanH2_exact : hsum (-q11EdgeS002G032082F02AtanDown ^ 2) 2 4 = q11EdgeS002G032082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G032082F02AtanDown = N3.frac (44232447927) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44232447927 : Int) * (44232447927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1956509449614766597329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanDown) = N3.frac (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F02AtanDown ^ 2) = (q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanDown) := pow_two q11EdgeS002G032082F02AtanDown
  have hBridge8 : (q11EdgeS002G032082F02AtanDown ^ 2) = N3.frac (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082F02AtanDown ^ 2)) = N3.frac (-1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082F02AtanH2 = N3.frac (135890152390756356883102311592611817040255247374770140693910075099021174157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3c7a0382e8300769
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082F02AtanH3 = N3.frac (16056308566274865345342842484420659662825082167911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_df9480ee5525bb3d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1956509449614766597329 : Int) * (16056308566274865345342842484420659662825082167911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-31414319435847298962319192918581735692202536930503816290720480102109719 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082F02AtanDown ^ 2)) * q11EdgeS002G032082F02AtanH3) = N3.frac (-31414319435847298962319192918581735692202536930503816290720480102109719) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-31414319435847298962319192918581735692202536930503816290720480102109719 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135890152390756356883102311592611817040255247374770140693910075099021174157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G032082F02AtanDown ^ 2)) * q11EdgeS002G032082F02AtanH3)) = N3.frac (135890152390756356883102311592611817040255247374770140693910075099021174157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135890152390756356883102311592611817040255247374770140693910075099021174157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135890152390756356883102311592611817040255247374770140693910075099021174157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G032082F02AtanDown ^ 2)) * q11EdgeS002G032082F02AtanH3)) = q11EdgeS002G032082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082F02AtanDown ^ 2) 2 3 q11EdgeS002G032082F02AtanH3 q11EdgeS002G032082F02AtanH2 q11EdgeS002G032082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d68db1df358cf571 : q11EdgeS002G032082F02AtanH1 = N3.frac (821557397727764065284800185612342398817210792459876224901460261777178273736536068130436339870501801) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G032082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F02AtanH1_exact : hsum (-q11EdgeS002G032082F02AtanDown ^ 2) 1 5 = q11EdgeS002G032082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G032082F02AtanDown = N3.frac (44232447927) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44232447927 : Int) * (44232447927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1956509449614766597329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanDown) = N3.frac (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F02AtanDown ^ 2) = (q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanDown) := pow_two q11EdgeS002G032082F02AtanDown
  have hBridge8 : (q11EdgeS002G032082F02AtanDown ^ 2) = N3.frac (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082F02AtanDown ^ 2)) = N3.frac (-1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082F02AtanH1 = N3.frac (821557397727764065284800185612342398817210792459876224901460261777178273736536068130436339870501801) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d68db1df358cf571
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082F02AtanH2 = N3.frac (135890152390756356883102311592611817040255247374770140693910075099021174157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3c7a0382e8300769
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1956509449614766597329 : Int) * (135890152390756356883102311592611817040255247374770140693910075099021174157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-265870367262105479094390420978388434943482882478363842716919078125440229670181209468021200026653 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082F02AtanDown ^ 2)) * q11EdgeS002G032082F02AtanH2) = N3.frac (-265870367262105479094390420978388434943482882478363842716919078125440229670181209468021200026653) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-265870367262105479094390420978388434943482882478363842716919078125440229670181209468021200026653 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821557397727764065284800185612342398817210792459876224901460261777178273736536068130436339870501801 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G032082F02AtanDown ^ 2)) * q11EdgeS002G032082F02AtanH2)) = N3.frac (821557397727764065284800185612342398817210792459876224901460261777178273736536068130436339870501801) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821557397727764065284800185612342398817210792459876224901460261777178273736536068130436339870501801 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821557397727764065284800185612342398817210792459876224901460261777178273736536068130436339870501801 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G032082F02AtanDown ^ 2)) * q11EdgeS002G032082F02AtanH2)) = q11EdgeS002G032082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082F02AtanDown ^ 2) 1 4 q11EdgeS002G032082F02AtanH2 q11EdgeS002G032082F02AtanH1 q11EdgeS002G032082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a418a726b444472e : q11EdgeS002G032082F02AtanH0 = N3.frac (993630408126108044494434237931188252091029474673231499126299435663946587980290824319227280056625984743745969536940939519917) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G032082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F02AtanH0_exact : hsum (-q11EdgeS002G032082F02AtanDown ^ 2) 0 6 = q11EdgeS002G032082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G032082F02AtanDown = N3.frac (44232447927) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44232447927 : Int) * (44232447927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1956509449614766597329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanDown) = N3.frac (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F02AtanDown ^ 2) = (q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanDown) := pow_two q11EdgeS002G032082F02AtanDown
  have hBridge8 : (q11EdgeS002G032082F02AtanDown ^ 2) = N3.frac (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082F02AtanDown ^ 2)) = N3.frac (-1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082F02AtanH0 = N3.frac (993630408126108044494434237931188252091029474673231499126299435663946587980290824319227280056625984743745969536940939519917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a418a726b444472e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082F02AtanH1 = N3.frac (821557397727764065284800185612342398817210792459876224901460261777178273736536068130436339870501801) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d68db1df358cf571
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1956509449614766597329 : Int) * (821557397727764065284800185612342398817210792459876224901460261777178273736536068130436339870501801 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-535794937351762523094643289971319525907255566019553313504416604202746496193035613186180956227080359076751672566845429843 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082F02AtanDown ^ 2)) * q11EdgeS002G032082F02AtanH1) = N3.frac (-535794937351762523094643289971319525907255566019553313504416604202746496193035613186180956227080359076751672566845429843) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-535794937351762523094643289971319525907255566019553313504416604202746496193035613186180956227080359076751672566845429843 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993630408126108044494434237931188252091029474673231499126299435663946587980290824319227280056625984743745969536940939519917 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G032082F02AtanDown ^ 2)) * q11EdgeS002G032082F02AtanH1)) = N3.frac (993630408126108044494434237931188252091029474673231499126299435663946587980290824319227280056625984743745969536940939519917) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993630408126108044494434237931188252091029474673231499126299435663946587980290824319227280056625984743745969536940939519917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993630408126108044494434237931188252091029474673231499126299435663946587980290824319227280056625984743745969536940939519917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G032082F02AtanDown ^ 2)) * q11EdgeS002G032082F02AtanH1)) = q11EdgeS002G032082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082F02AtanDown ^ 2) 0 5 q11EdgeS002G032082F02AtanH1 q11EdgeS002G032082F02AtanH0 q11EdgeS002G032082F02AtanH1_exact hBridge33
theorem q11EdgeS002G032082F02AtanP0_exact : (q11EdgeS002G032082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G032082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G032082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G032082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6d42023ce85a6b82 : q11EdgeS002G032082F02AtanP1 = N3.frac (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G032082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F02AtanP1_exact : (q11EdgeS002G032082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G032082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G032082F02AtanP1 = N3.frac (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6d42023ce85a6b82
  have hBridge2 : q11EdgeS002G032082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G032082F02AtanDown = N3.frac (44232447927) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44232447927 : Int) * (44232447927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1956509449614766597329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanDown) = N3.frac (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F02AtanDown ^ 2) = (q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanDown) := pow_two q11EdgeS002G032082F02AtanDown
  have hBridge10 : (q11EdgeS002G032082F02AtanDown ^ 2) = N3.frac (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1956509449614766597329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1956509449614766597329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F02AtanP0 * (q11EdgeS002G032082F02AtanDown ^ 2)) = N3.frac (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1956509449614766597329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1956509449614766597329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082F02AtanP0 * (q11EdgeS002G032082F02AtanDown ^ 2)) = q11EdgeS002G032082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F02AtanDown ^ 2) 0 q11EdgeS002G032082F02AtanP0 q11EdgeS002G032082F02AtanP1 q11EdgeS002G032082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b6042f98aad28f35 : q11EdgeS002G032082F02AtanP2 = N3.frac (3827929226431876914585471292633476829934241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G032082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F02AtanP2_exact : (q11EdgeS002G032082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G032082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G032082F02AtanP2 = N3.frac (3827929226431876914585471292633476829934241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b6042f98aad28f35
  have hBridge2 : q11EdgeS002G032082F02AtanP1 = N3.frac (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6d42023ce85a6b82
  have hBridge3 : q11EdgeS002G032082F02AtanDown = N3.frac (44232447927) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44232447927 : Int) * (44232447927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1956509449614766597329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanDown) = N3.frac (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F02AtanDown ^ 2) = (q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanDown) := pow_two q11EdgeS002G032082F02AtanDown
  have hBridge10 : (q11EdgeS002G032082F02AtanDown ^ 2) = N3.frac (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1956509449614766597329 : Int) * (1956509449614766597329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3827929226431876914585471292633476829934241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F02AtanP1 * (q11EdgeS002G032082F02AtanDown ^ 2)) = N3.frac (3827929226431876914585471292633476829934241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3827929226431876914585471292633476829934241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3827929226431876914585471292633476829934241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082F02AtanP1 * (q11EdgeS002G032082F02AtanDown ^ 2)) = q11EdgeS002G032082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F02AtanDown ^ 2) 1 q11EdgeS002G032082F02AtanP1 q11EdgeS002G032082F02AtanP2 q11EdgeS002G032082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e8706822a6d7164e : q11EdgeS002G032082F02AtanP3 = N3.frac (7489379703970510763541196640754298868601002339436643950396242289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G032082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F02AtanP3_exact : (q11EdgeS002G032082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G032082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G032082F02AtanP3 = N3.frac (7489379703970510763541196640754298868601002339436643950396242289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e8706822a6d7164e
  have hBridge2 : q11EdgeS002G032082F02AtanP2 = N3.frac (3827929226431876914585471292633476829934241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b6042f98aad28f35
  have hBridge3 : q11EdgeS002G032082F02AtanDown = N3.frac (44232447927) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44232447927 : Int) * (44232447927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1956509449614766597329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanDown) = N3.frac (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F02AtanDown ^ 2) = (q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanDown) := pow_two q11EdgeS002G032082F02AtanDown
  have hBridge10 : (q11EdgeS002G032082F02AtanDown ^ 2) = N3.frac (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3827929226431876914585471292633476829934241 : Int) * (1956509449614766597329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (7489379703970510763541196640754298868601002339436643950396242289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F02AtanP2 * (q11EdgeS002G032082F02AtanDown ^ 2)) = N3.frac (7489379703970510763541196640754298868601002339436643950396242289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7489379703970510763541196640754298868601002339436643950396242289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (7489379703970510763541196640754298868601002339436643950396242289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082F02AtanP2 * (q11EdgeS002G032082F02AtanDown ^ 2)) = q11EdgeS002G032082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F02AtanDown ^ 2) 2 q11EdgeS002G032082F02AtanP2 q11EdgeS002G032082F02AtanP3 q11EdgeS002G032082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1e867257ce437985 : q11EdgeS002G032082F02AtanP4 = N3.frac (14653042162571347602939380141463235393137276011357851912573169600682279294276384246081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G032082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F02AtanP4_exact : (q11EdgeS002G032082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G032082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G032082F02AtanP4 = N3.frac (14653042162571347602939380141463235393137276011357851912573169600682279294276384246081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1e867257ce437985
  have hBridge2 : q11EdgeS002G032082F02AtanP3 = N3.frac (7489379703970510763541196640754298868601002339436643950396242289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e8706822a6d7164e
  have hBridge3 : q11EdgeS002G032082F02AtanDown = N3.frac (44232447927) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44232447927 : Int) * (44232447927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1956509449614766597329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanDown) = N3.frac (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F02AtanDown ^ 2) = (q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanDown) := pow_two q11EdgeS002G032082F02AtanDown
  have hBridge10 : (q11EdgeS002G032082F02AtanDown ^ 2) = N3.frac (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7489379703970510763541196640754298868601002339436643950396242289 : Int) * (1956509449614766597329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (14653042162571347602939380141463235393137276011357851912573169600682279294276384246081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F02AtanP3 * (q11EdgeS002G032082F02AtanDown ^ 2)) = N3.frac (14653042162571347602939380141463235393137276011357851912573169600682279294276384246081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14653042162571347602939380141463235393137276011357851912573169600682279294276384246081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (14653042162571347602939380141463235393137276011357851912573169600682279294276384246081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082F02AtanP3 * (q11EdgeS002G032082F02AtanDown ^ 2)) = q11EdgeS002G032082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F02AtanDown ^ 2) 3 q11EdgeS002G032082F02AtanP3 q11EdgeS002G032082F02AtanP4 q11EdgeS002G032082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1d37d5ccd74e26c5 : q11EdgeS002G032082F02AtanP5 = N3.frac (28668815456674436592616756428024900021008098160133033358986492004873718554260663913582541927613557373317649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G032082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F02AtanP5_exact : (q11EdgeS002G032082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G032082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G032082F02AtanP5 = N3.frac (28668815456674436592616756428024900021008098160133033358986492004873718554260663913582541927613557373317649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1d37d5ccd74e26c5
  have hBridge2 : q11EdgeS002G032082F02AtanP4 = N3.frac (14653042162571347602939380141463235393137276011357851912573169600682279294276384246081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1e867257ce437985
  have hBridge3 : q11EdgeS002G032082F02AtanDown = N3.frac (44232447927) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44232447927 : Int) * (44232447927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1956509449614766597329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanDown) = N3.frac (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F02AtanDown ^ 2) = (q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanDown) := pow_two q11EdgeS002G032082F02AtanDown
  have hBridge10 : (q11EdgeS002G032082F02AtanDown ^ 2) = N3.frac (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14653042162571347602939380141463235393137276011357851912573169600682279294276384246081 : Int) * (1956509449614766597329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (28668815456674436592616756428024900021008098160133033358986492004873718554260663913582541927613557373317649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F02AtanP4 * (q11EdgeS002G032082F02AtanDown ^ 2)) = N3.frac (28668815456674436592616756428024900021008098160133033358986492004873718554260663913582541927613557373317649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28668815456674436592616756428024900021008098160133033358986492004873718554260663913582541927613557373317649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (28668815456674436592616756428024900021008098160133033358986492004873718554260663913582541927613557373317649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082F02AtanP4 * (q11EdgeS002G032082F02AtanDown ^ 2)) = q11EdgeS002G032082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F02AtanDown ^ 2) 4 q11EdgeS002G032082F02AtanP4 q11EdgeS002G032082F02AtanP5 q11EdgeS002G032082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5c0bfa04abd1cf79 : q11EdgeS002G032082F02AtanP6 = N3.frac (56090808350245415437958832193343373611788298637820363986147890950973757437088087395879604332280198828417064038609011051591959521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G032082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F02AtanP6_exact : (q11EdgeS002G032082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G032082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G032082F02AtanP6 = N3.frac (56090808350245415437958832193343373611788298637820363986147890950973757437088087395879604332280198828417064038609011051591959521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5c0bfa04abd1cf79
  have hBridge2 : q11EdgeS002G032082F02AtanP5 = N3.frac (28668815456674436592616756428024900021008098160133033358986492004873718554260663913582541927613557373317649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1d37d5ccd74e26c5
  have hBridge3 : q11EdgeS002G032082F02AtanDown = N3.frac (44232447927) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44232447927 : Int) * (44232447927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1956509449614766597329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanDown) = N3.frac (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F02AtanDown ^ 2) = (q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanDown) := pow_two q11EdgeS002G032082F02AtanDown
  have hBridge10 : (q11EdgeS002G032082F02AtanDown ^ 2) = N3.frac (1956509449614766597329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28668815456674436592616756428024900021008098160133033358986492004873718554260663913582541927613557373317649 : Int) * (1956509449614766597329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (56090808350245415437958832193343373611788298637820363986147890950973757437088087395879604332280198828417064038609011051591959521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F02AtanP5 * (q11EdgeS002G032082F02AtanDown ^ 2)) = N3.frac (56090808350245415437958832193343373611788298637820363986147890950973757437088087395879604332280198828417064038609011051591959521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56090808350245415437958832193343373611788298637820363986147890950973757437088087395879604332280198828417064038609011051591959521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (56090808350245415437958832193343373611788298637820363986147890950973757437088087395879604332280198828417064038609011051591959521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082F02AtanP5 * (q11EdgeS002G032082F02AtanDown ^ 2)) = q11EdgeS002G032082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F02AtanDown ^ 2) 5 q11EdgeS002G032082F02AtanP5 q11EdgeS002G032082F02AtanP6 q11EdgeS002G032082F02AtanP5_exact hBridge19
def q11EdgeS002G032082F02AtanSeries : QI := ⟨((690730851338656055186529592256114662587640565294483201906658454818354338669253220650490676418743207902736039761616986517709152243619182120014111616875856150697 : Rat) / (5005 * 2 ^ 520)), ((690730851354280408591257128216566236065852239659334751982424146719296417006232212776845954897681749221276434478761495193368220944228896354720771657517597966167 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G032082F02AtanShifted : QI := ⟨((690730851338656055186529592256114662587640565294483201906658454818354338669253220650490676418743207902736039761616986517709152243619182120014111616875856150697 : Rat) / (5005 * 2 ^ 520)), ((690730851354280408591257128216566236065852239659334751982424146719296417006232212776845954897681749221276434478761495193368220944228896354720771657517597966167 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G032082F02AtanPositive : QI := ⟨((501522531849402144985436421215008172775140760773724080098036819223312789699994590093539772686586242361563467417115941803196146455978775765193315088790942414615388302126031173 : Rat) / (95462799072265625 * 2 ^ 520)), ((501522531849700155878125617166142584158520176440559054057136579299720893400098868966209267078241243289883854727543053596615268938219369074040669003347220573207132391805607611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G032082F02AtanValue : QI := ⟨((1682900216841 : Rat) / 1099511627776), ((1682900216843 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_208544600c998a42 : q11EdgeS002G032082F02AtanSeries.lo = N3.frac (690730851338656055186529592256114662587640565294483201906658454818354338669253220650490676418743207902736039761616986517709152243619182120014111616875856150697) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ad15d2aa7468805 : q11EdgeS002G032082F02AtanSeries.hi = N3.frac (690730851354280408591257128216566236065852239659334751982424146719296417006232212776845954897681749221276434478761495193368220944228896354720771657517597966167) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F02AtanSeries_exact : atser q11EdgeS002G032082F02AtanRatio = q11EdgeS002G032082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G032082F02AtanRatio q11EdgeS002G032082F02AtanDown q11EdgeS002G032082F02AtanUp q11EdgeS002G032082F02AtanH0 q11EdgeS002G032082F02AtanP6 q11EdgeS002G032082F02AtanSeries
    q11EdgeS002G032082F02AtanDown_exact q11EdgeS002G032082F02AtanUp_exact q11EdgeS002G032082F02AtanH0_exact q11EdgeS002G032082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082F02AtanDown = N3.frac (44232447927) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G032082F02AtanUp = N3.frac (5529055991) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G032082F02AtanH0 = N3.frac (993630408126108044494434237931188252091029474673231499126299435663946587980290824319227280056625984743745969536940939519917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a418a726b444472e
  have hBridge7 : q11EdgeS002G032082F02AtanP6 = N3.frac (56090808350245415437958832193343373611788298637820363986147890950973757437088087395879604332280198828417064038609011051591959521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5c0bfa04abd1cf79
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (44232447927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44232447927 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G032082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (44232447927 : Int) * (993630408126108044494434237931188252091029474673231499126299435663946587980290824319227280056625984743745969536940939519917 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (43950705286121831727275861470617212569850610102305877625920185784215004124147537989016125889982554481492840036458868410189185081862059 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanH0) = N3.frac (43950705286121831727275861470617212569850610102305877625920185784215004124147537989016125889982554481492840036458868410189185081862059) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (44232447927 : Int) * (56090808350245415437958832193343373611788298637820363986147890950973757437088087395879604332280198828417064038609011051591959521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2481033759535567116029995944161791969313931832845314282797472735809821235779527804250269632988947499851164192925997398852508859964524362967 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanP6) = N3.frac (2481033759535567116029995944161791969313931832845314282797472735809821235779527804250269632988947499851164192925997398852508859964524362967) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2481033759535567116029995944161791969313931832845314282797472735809821235779527804250269632988947499851164192925997398852508859964524362967 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2481033759535567116029995944161791969313931832845314282797472735809821235779527804250269632988947499851164192925997398852508859964524362967 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanP6) / (13 : Rat)) = N3.frac (2481033759535567116029995944161791969313931832845314282797472735809821235779527804250269632988947499851164192925997398852508859964524362967) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((43950705286121831727275861470617212569850610102305877625920185784215004124147537989016125889982554481492840036458868410189185081862059 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2481033759535567116029995944161791969313931832845314282797472735809821235779527804250269632988947499851164192925997398852508859964524362967 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (690730851338656055186529592256114662587640565294483201906658454818354338669253220650490676418743207902736039761616986517709152243619182120014111616875856150697 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanH0) - ((q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanP6) / (13 : Rat))) = N3.frac (690730851338656055186529592256114662587640565294483201906658454818354338669253220650490676418743207902736039761616986517709152243619182120014111616875856150697) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((43950705286121831727275861470617212569850610102305877625920185784215004124147537989016125889982554481492840036458868410189185081862059 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2481033759535567116029995944161791969313931832845314282797472735809821235779527804250269632988947499851164192925997398852508859964524362967 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (690730851338656057096925587098501341930737442299063018278385966109246336423307227224053027968979617175443657163106561403105580796637179236445933789559615635287 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanH0) + ((q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanP6) / (13 : Rat))) = N3.frac (690730851338656057096925587098501341930737442299063018278385966109246336423307227224053027968979617175443657163106561403105580796637179236445933789559615635287) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5529055991 : Int) * 1099511627776 - (44232447927 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G032082F02AtanUp - q11EdgeS002G032082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((690730851338656057096925587098501341930737442299063018278385966109246336423307227224053027968979617175443657163106561403105580796637179236445933789559615635287 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (690730851354280408591257128216566236065852239659334751982424146719296417006232212776845954897681749221276434478761495193368220944228896354720771657517597966167 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanH0) + ((q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G032082F02AtanUp - q11EdgeS002G032082F02AtanDown)) = N3.frac (690730851354280408591257128216566236065852239659334751982424146719296417006232212776845954897681749221276434478761495193368220944228896354720771657517597966167) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G032082F02AtanSeries.lo = N3.frac (690730851338656055186529592256114662587640565294483201906658454818354338669253220650490676418743207902736039761616986517709152243619182120014111616875856150697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_208544600c998a42
  have hBridge52 : q11EdgeS002G032082F02AtanSeries.hi = N3.frac (690730851354280408591257128216566236065852239659334751982424146719296417006232212776845954897681749221276434478761495193368220944228896354720771657517597966167) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ad15d2aa7468805
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (690730851338656055186529592256114662587640565294483201906658454818354338669253220650490676418743207902736039761616986517709152243619182120014111616875856150697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (690730851338656055186529592256114662587640565294483201906658454818354338669253220650490676418743207902736039761616986517709152243619182120014111616875856150697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanH0) - ((q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanP6) / (13 : Rat))) = q11EdgeS002G032082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (690730851354280408591257128216566236065852239659334751982424146719296417006232212776845954897681749221276434478761495193368220944228896354720771657517597966167 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (690730851354280408591257128216566236065852239659334751982424146719296417006232212776845954897681749221276434478761495193368220944228896354720771657517597966167 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanH0) + ((q11EdgeS002G032082F02AtanDown * q11EdgeS002G032082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G032082F02AtanUp - q11EdgeS002G032082F02AtanDown)) = q11EdgeS002G032082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c814e58e88fe3e79 : q11EdgeS002G032082F02AtanShifted.lo = N3.frac (690730851338656055186529592256114662587640565294483201906658454818354338669253220650490676418743207902736039761616986517709152243619182120014111616875856150697) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a4516a4d14697446 : q11EdgeS002G032082F02AtanShifted.hi = N3.frac (690730851354280408591257128216566236065852239659334751982424146719296417006232212776845954897681749221276434478761495193368220944228896354720771657517597966167) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F02AtanShifted_exact : atanS q11EdgeS002G032082F02AtanReduced = q11EdgeS002G032082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G032082F02AtanReduced q11EdgeS002G032082F02AtanRatio q11EdgeS002G032082F02AtanIndex q11EdgeS002G032082F02AtanSeries q11EdgeS002G032082F02AtanShifted
    q11EdgeS002G032082F02AtanIndex_exact q11EdgeS002G032082F02AtanRatio_exact q11EdgeS002G032082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082F02AtanSeries.lo = N3.frac (690730851338656055186529592256114662587640565294483201906658454818354338669253220650490676418743207902736039761616986517709152243619182120014111616875856150697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_208544600c998a42
  have hBridge5 : q11EdgeS002G032082F02AtanSeries.hi = N3.frac (690730851354280408591257128216566236065852239659334751982424146719296417006232212776845954897681749221276434478761495193368220944228896354720771657517597966167) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ad15d2aa7468805
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (690730851338656055186529592256114662587640565294483201906658454818354338669253220650490676418743207902736039761616986517709152243619182120014111616875856150697 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (690730851338656055186529592256114662587640565294483201906658454818354338669253220650490676418743207902736039761616986517709152243619182120014111616875856150697 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G032082F02AtanSeries.lo) = N3.frac (690730851338656055186529592256114662587640565294483201906658454818354338669253220650490676418743207902736039761616986517709152243619182120014111616875856150697) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (690730851354280408591257128216566236065852239659334751982424146719296417006232212776845954897681749221276434478761495193368220944228896354720771657517597966167 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (690730851354280408591257128216566236065852239659334751982424146719296417006232212776845954897681749221276434478761495193368220944228896354720771657517597966167 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G032082F02AtanSeries.hi) = N3.frac (690730851354280408591257128216566236065852239659334751982424146719296417006232212776845954897681749221276434478761495193368220944228896354720771657517597966167) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G032082F02AtanShifted.lo = N3.frac (690730851338656055186529592256114662587640565294483201906658454818354338669253220650490676418743207902736039761616986517709152243619182120014111616875856150697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c814e58e88fe3e79
  have hBridge17 : q11EdgeS002G032082F02AtanShifted.hi = N3.frac (690730851354280408591257128216566236065852239659334751982424146719296417006232212776845954897681749221276434478761495193368220944228896354720771657517597966167) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4516a4d14697446
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (690730851338656055186529592256114662587640565294483201906658454818354338669253220650490676418743207902736039761616986517709152243619182120014111616875856150697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (690730851338656055186529592256114662587640565294483201906658454818354338669253220650490676418743207902736039761616986517709152243619182120014111616875856150697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G032082F02AtanSeries.lo) = q11EdgeS002G032082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (690730851354280408591257128216566236065852239659334751982424146719296417006232212776845954897681749221276434478761495193368220944228896354720771657517597966167 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (690730851354280408591257128216566236065852239659334751982424146719296417006232212776845954897681749221276434478761495193368220944228896354720771657517597966167 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G032082F02AtanSeries.hi) = q11EdgeS002G032082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G032082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_88e82ddca637325b : q11EdgeS002G032082F02AtanPositive.lo = N3.frac (501522531849402144985436421215008172775140760773724080098036819223312789699994590093539772686586242361563467417115941803196146455978775765193315088790942414615388302126031173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_034dbe79d53be68f : q11EdgeS002G032082F02AtanPositive.hi = N3.frac (501522531849700155878125617166142584158520176440559054057136579299720893400098868966209267078241243289883854727543053596615268938219369074040669003347220573207132391805607611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F02AtanPositive_exact : atanP q11EdgeS002G032082F02AtanMagnitude = q11EdgeS002G032082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G032082F02AtanMagnitude q11EdgeS002G032082F02AtanReduced q11EdgeS002G032082F02AtanShifted q11EdgeS002G032082F02AtanPositive
    q11EdgeS002G032082F02AtanReduced_exact q11EdgeS002G032082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082F02AtanMagnitude = N3.frac (24619911400457134258541) (990438774350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt7 : (1 : Int) * 990438774350000000000 < (24619911400457134258541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23629472626107134258540 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G032082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G032082F02AtanShifted.lo = N3.frac (690730851338656055186529592256114662587640565294483201906658454818354338669253220650490676418743207902736039761616986517709152243619182120014111616875856150697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c814e58e88fe3e79
  have hBridge24 : q11EdgeS002G032082F02AtanShifted.hi = N3.frac (690730851354280408591257128216566236065852239659334751982424146719296417006232212776845954897681749221276434478761495193368220944228896354720771657517597966167) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4516a4d14697446
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (690730851354280408591257128216566236065852239659334751982424146719296417006232212776845954897681749221276434478761495193368220944228896354720771657517597966167 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (501522531849402144985436421215008172775140760773724080098036819223312789699994590093539772686586242361563467417115941803196146455978775765193315088790942414615388302126031173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G032082F02AtanShifted.hi) = N3.frac (501522531849402144985436421215008172775140760773724080098036819223312789699994590093539772686586242361563467417115941803196146455978775765193315088790942414615388302126031173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (690730851338656055186529592256114662587640565294483201906658454818354338669253220650490676418743207902736039761616986517709152243619182120014111616875856150697 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (501522531849700155878125617166142584158520176440559054057136579299720893400098868966209267078241243289883854727543053596615268938219369074040669003347220573207132391805607611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G032082F02AtanShifted.lo) = N3.frac (501522531849700155878125617166142584158520176440559054057136579299720893400098868966209267078241243289883854727543053596615268938219369074040669003347220573207132391805607611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G032082F02AtanPositive.lo = N3.frac (501522531849402144985436421215008172775140760773724080098036819223312789699994590093539772686586242361563467417115941803196146455978775765193315088790942414615388302126031173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88e82ddca637325b
  have hBridge46 : q11EdgeS002G032082F02AtanPositive.hi = N3.frac (501522531849700155878125617166142584158520176440559054057136579299720893400098868966209267078241243289883854727543053596615268938219369074040669003347220573207132391805607611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_034dbe79d53be68f
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (501522531849402144985436421215008172775140760773724080098036819223312789699994590093539772686586242361563467417115941803196146455978775765193315088790942414615388302126031173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (501522531849402144985436421215008172775140760773724080098036819223312789699994590093539772686586242361563467417115941803196146455978775765193315088790942414615388302126031173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G032082F02AtanShifted.hi) = q11EdgeS002G032082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (501522531849700155878125617166142584158520176440559054057136579299720893400098868966209267078241243289883854727543053596615268938219369074040669003347220573207132391805607611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (501522531849700155878125617166142584158520176440559054057136579299720893400098868966209267078241243289883854727543053596615268938219369074040669003347220573207132391805607611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G032082F02AtanShifted.lo) = q11EdgeS002G032082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G032082F02AtanValue_exact : atanI q11EdgeS002G032082F02AtanArgument = q11EdgeS002G032082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G032082F02AtanArgument q11EdgeS002G032082F02AtanMagnitude q11EdgeS002G032082F02AtanPositive q11EdgeS002G032082F02AtanValue
    q11EdgeS002G032082F02AtanMagnitude_exact q11EdgeS002G032082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082F02AtanArgument = N3.frac (24619911400457134258541) (990438774350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt7 : (0 : Int) * 990438774350000000000 ≤ (24619911400457134258541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24619911400457134258541 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G032082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G032082F02AtanPositive.lo = N3.frac (501522531849402144985436421215008172775140760773724080098036819223312789699994590093539772686586242361563467417115941803196146455978775765193315088790942414615388302126031173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88e82ddca637325b
  have hBridge10 : q11EdgeS002G032082F02AtanPositive.hi = N3.frac (501522531849700155878125617166142584158520176440559054057136579299720893400098868966209267078241243289883854727543053596615268938219369074040669003347220573207132391805607611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_034dbe79d53be68f
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1682900216841 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (501522531849402144985436421215008172775140760773724080098036819223312789699994590093539772686586242361563467417115941803196146455978775765193315088790942414615388302126031173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 322589144128288054114126056951117129859733329491798488697845208392765456772851147200200988897779194611486863144405246273676839853714311477281713129935763448901416527748661248 rfl
  have hInt13 : (501522531849402144985436421215008172775140760773724080098036819223312789699994590093539772686586242361563467417115941803196146455978775765193315088790942414615388302126031173 : Int) * 1099511627776 < ((1682900216841 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5077255722115747074194231701325545277152539317112296729432257553657536247256775743614347344043811519316893936763516834345807526528816367356472481760774151098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G032082F02AtanPositive.lo) = N3.frac (1682900216841) 1099511627776 := root129_rdn_cert (1682900216841 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1682900216843 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (501522531849700155878125617166142584158520176440559054057136579299720893400098868966209267078241243289883854727543053596615268938219369074040669003347220573207132391805607611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 322589185993560951206230982205799766376286176419236152453099977025406667984225241283878593964296337815171411847822488219526593148239188536782546431683649727319828135344603135 rfl
  have hInt17 : (501522531849700155878125617166142584158520176440559054057136579299720893400098868966209267078241243289883854727543053596615268938219369074040669003347220573207132391805607611 : Int) * 1099511627776 ≤ (1682900216843 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5077213856842849982089306446642908760599692389674632974177488921016325035882681659936742277526668315632345233346274888496054232003939307855639180012887872680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G032082F02AtanPositive.hi) = N3.frac (1682900216843) 1099511627776 := root129_rup_cert (1682900216843 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G032082F02AtanValue.lo = N3.frac (1682900216841) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G032082F02AtanValue.hi = N3.frac (1682900216843) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1682900216841 : Int) * 1099511627776 = (1682900216841 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G032082F02AtanPositive.lo) = q11EdgeS002G032082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1682900216843 : Int) * 1099511627776 = (1682900216843 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G032082F02AtanPositive.hi) = q11EdgeS002G032082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G032082F02 : EV := ⟨⟨((3487821163781 : Rat) / 1099511627776), ((871955290979 : Rat) / 274877906944)⟩, ⟨((3490886846047 : Rat) / 2199023255552), ((1745443423051 : Rat) / 1099511627776)⟩, ⟨((1682900216841 : Rat) / 1099511627776), ((1682900216843 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G032082F02AtU_exact : edge q11EdgeS002G032082F02U q11EdgeS002G032082Y = q11EdgeS002G032082F02 := by
  refine q11Edge082_exact q11EdgeS002G032082F02U q11EdgeS002G032082Y q11EdgeS002G032082F02LogArgument q11EdgeS002G032082F02AtanArgument q11EdgeS002G032082F02LogValue q11EdgeS002G032082F02AtanValue q11EdgeS002G032082F02
    q11EdgeS002G032082F02LogArgument_exact q11EdgeS002G032082F02AtanArgument_exact q11EdgeS002G032082F02LogValue_exact q11EdgeS002G032082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082F02U = N3.frac (24619911400457134258541) (5037412290602236045000) := rfl
  have hBridge5 : q11EdgeS002G032082Y = N3.frac (198087754870000000) (1007482458120447209) := rfl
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
  have hInt17 : 0 < (5037412290602236045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5037412290602236044999 rfl
  have hInt18 : (0 : Int) * 5037412290602236045000 ≤ (24619911400457134258541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24619911400457134258541 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G032082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1007482458120447209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007482458120447208 rfl
  have hInt22 : (0 : Int) * 1007482458120447209 ≤ (198087754870000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198087754870000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G032082F02LogValue.lo = N3.frac (3490886846047) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G032082F02LogValue.hi = N3.frac (1745443423051) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3490886846047 : Int) * (2199023255552 : Int) = (3490886846047 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F02LogValue.lo) = N3.frac (3490886846047) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1745443423051 : Int) * (1099511627776 : Int) = (1745443423051 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F02LogValue.hi) = N3.frac (1745443423051) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G032082F02AtanValue.lo = N3.frac (1682900216841) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G032082F02AtanValue.hi = N3.frac (1682900216843) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3490886846047 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1291863590495 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F02LogValue.lo) - (1 : Rat)) = N3.frac (1291863590495) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2215477354967557320473332154368000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24619911400457134258541 : Int) * (1291863590495 : Int) * (2215477354967557320473332154368000 : Int) = (6361113427892667449515409176033559 : Int) * 5037412290602236045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F02LogValue.lo) - (1 : Rat))) = N3.frac (6361113427892667449515409176033559) (2215477354967557320473332154368000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8654208417842020783098953728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (198087754870000000 : Int) * (1682900216841 : Int) * (8654208417842020783098953728 : Int) = (2604390043939608232544296875 : Int) * 1007482458120447209 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G032082Y * q11EdgeS002G032082F02AtanValue.lo) = N3.frac (2604390043939608232544296875) (8654208417842020783098953728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2215477354967557320473332154368000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8654208417842020783098953728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2215477354967557320473332154368000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((6361113427892667449515409176033559 : Int) * 8654208417842020783098953728 + (2604390043939608232544296875 : Int) * 2215477354967557320473332154368000) * (2215477354967557320473332154368000 : Int) = (7027837279141207157046749176033559 : Int) * 2215477354967557320473332154368000 * 8654208417842020783098953728 := rfl
  have hBridge57 : ((q11EdgeS002G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082F02AtanValue.lo)) = N3.frac (7027837279141207157046749176033559) (2215477354967557320473332154368000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1745443423051 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (645931795275 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F02LogValue.hi) - (1 : Rat)) = N3.frac (645931795275) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (221547735496755732047333215436800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24619911400457134258541 : Int) * (645931795275 : Int) * (221547735496755732047333215436800 : Int) = (636111342816348647492043765287751 : Int) * 5037412290602236045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F02LogValue.hi) - (1 : Rat))) = N3.frac (636111342816348647492043765287751) (221547735496755732047333215436800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8654208417842020783098953728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (198087754870000000 : Int) * (1682900216843 : Int) * (8654208417842020783098953728 : Int) = (2604390043942703353714140625 : Int) * 1007482458120447209 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G032082Y * q11EdgeS002G032082F02AtanValue.hi) = N3.frac (2604390043942703353714140625) (8654208417842020783098953728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (221547735496755732047333215436800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8654208417842020783098953728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (221547735496755732047333215436800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((636111342816348647492043765287751 : Int) * 8654208417842020783098953728 + (2604390043942703353714140625 : Int) * 221547735496755732047333215436800) * (221547735496755732047333215436800 : Int) = (702783727941281853347125765287751 : Int) * 221547735496755732047333215436800 * 8654208417842020783098953728 := rfl
  have hBridge77 : ((q11EdgeS002G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082F02AtanValue.hi)) = N3.frac (702783727941281853347125765287751) (221547735496755732047333215436800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2215477354967557320473332154368000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3487821163781 : Int) * 2215477354967557320473332154368000 ≤ (7027837279141207157046749176033559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6157609969123047079520747126784 rfl
  have hInt80 : (7027837279141207157046749176033559 : Int) * 1099511627776 < ((3487821163781 : Int)+1) * 2215477354967557320473332154368000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2209319744998434273393811407241215 rfl
  have hBridge81 : (rdn ((q11EdgeS002G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082F02AtanValue.lo))) = N3.frac (3487821163781) 1099511627776 := root129_rdn_cert (3487821163781 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (221547735496755732047333215436800 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3487821163916 : Int)-1) * 221547735496755732047333215436800 < (702783727941281853347125765287751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177205865930762825905597921099775 rfl
  have hInt84 : (702783727941281853347125765287751 : Int) * 1099511627776 ≤ (3487821163916 : Int) * 221547735496755732047333215436800 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44341869565992906141735294337024 rfl
  have hBridge85 : (rup ((q11EdgeS002G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082F02AtanValue.hi))) = N3.frac (3487821163916) 1099511627776 := root129_rup_cert (3487821163916 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G032082F02.g.lo = N3.frac (3487821163781) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3487821163781 : Int) * 1099511627776 = (3487821163781 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082F02AtanValue.lo))) = q11EdgeS002G032082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G032082F02.g.hi = N3.frac (871955290979) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3487821163916 : Int) * 274877906944 = (871955290979 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082F02AtanValue.hi))) = q11EdgeS002G032082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G032082F02.l.lo = N3.frac (3490886846047) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3490886846047 : Int) * 2199023255552 = (3490886846047 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F02LogValue.lo) = q11EdgeS002G032082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G032082F02.l.hi = N3.frac (1745443423051) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1745443423051 : Int) * 1099511627776 = (1745443423051 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F02LogValue.hi) = q11EdgeS002G032082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G032082F02.a.lo = N3.frac (1682900216841) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1682900216841 : Int) * 1099511627776 = (1682900216841 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G032082F02AtanValue.lo = q11EdgeS002G032082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G032082F02.a.hi = N3.frac (1682900216843) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1682900216843 : Int) * 1099511627776 = (1682900216843 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G032082F02AtanValue.hi = q11EdgeS002G032082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G032082F02_exact : edge (q11EdgeS002G032082X + frequencyEdge 2) q11EdgeS002G032082Y = q11EdgeS002G032082F02 := by
  rw [q11EdgeS002G032082F02U_exact]
  exact q11EdgeS002G032082F02AtU_exact

end Li2Lean.P0.Q11Data
end
