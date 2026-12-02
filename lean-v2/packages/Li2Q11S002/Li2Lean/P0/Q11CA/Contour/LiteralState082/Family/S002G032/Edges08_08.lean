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
def q11EdgeS002G032082P08U : Rat := ((5729615310698749089791 : Rat) / 5037412290602236045000)
def q11EdgeS002G032082P08LogArgument : Rat := ((33809460574329453283840906890903750980423681 : Rat) / 25375522585510466609490674353897242025000000)
def q11EdgeS002G032082P08AtanArgument : Rat := ((5729615310698749089791 : Rat) / 990438774350000000000)
theorem q11EdgeS002G032082P08U_exact : q11EdgeS002G032082X - pinnedEdge 8 = q11EdgeS002G032082P08U := by
  have hBridge1 : q11EdgeS002G032082X = N3.frac (12026380673951544146041) (5037412290602236045000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026380673951544146041 : Int) * 32 - (40 : Int) * 5037412290602236045000) * (5037412290602236045000 : Int) = (5729615310698749089791 : Int) * 5037412290602236045000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G032082X - pinnedEdge 8) = N3.frac (5729615310698749089791) (5037412290602236045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G032082P08U = N3.frac (5729615310698749089791) (5037412290602236045000) := rfl
  have hInt9 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5729615310698749089791 : Int) * 5037412290602236045000 = (5729615310698749089791 : Int) * 5037412290602236045000 := rfl
  have hBridge12 : (q11EdgeS002G032082X - pinnedEdge 8) = q11EdgeS002G032082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G032082P08LogArgument_exact : q11EdgeS002G032082P08U ^ 2 + q11EdgeS002G032082Y ^ 2 = q11EdgeS002G032082P08LogArgument := by
  have hBridge1 : q11EdgeS002G032082P08U = N3.frac (5729615310698749089791) (5037412290602236045000) := rfl
  have hInt2 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5729615310698749089791 : Int) * (5729615310698749089791 : Int) * (25375522585510466609490674353897242025000000 : Int) = (32828491608593523065918406890903750980423681 : Int) * 5037412290602236045000 * 5037412290602236045000 := rfl
  have hBridge6 : (q11EdgeS002G032082P08U * q11EdgeS002G032082P08U) = N3.frac (32828491608593523065918406890903750980423681) (25375522585510466609490674353897242025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P08U ^ 2) = (q11EdgeS002G032082P08U * q11EdgeS002G032082P08U) := pow_two q11EdgeS002G032082P08U
  have hBridge8 : (q11EdgeS002G032082P08U ^ 2) = N3.frac (32828491608593523065918406890903750980423681) (25375522585510466609490674353897242025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((32828491608593523065918406890903750980423681 : Int) * 1015020903420418664379626974155889681 + (39238758629437208716900000000000000 : Int) * 25375522585510466609490674353897242025000000) * (25375522585510466609490674353897242025000000 : Int) = (33809460574329453283840906890903750980423681 : Int) * 25375522585510466609490674353897242025000000 * 1015020903420418664379626974155889681 := rfl
  have hBridge21 : ((q11EdgeS002G032082P08U ^ 2) + (q11EdgeS002G032082Y ^ 2)) = N3.frac (33809460574329453283840906890903750980423681) (25375522585510466609490674353897242025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G032082P08LogArgument = N3.frac (33809460574329453283840906890903750980423681) (25375522585510466609490674353897242025000000) := rfl
  have hInt23 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33809460574329453283840906890903750980423681 : Int) * 25375522585510466609490674353897242025000000 = (33809460574329453283840906890903750980423681 : Int) * 25375522585510466609490674353897242025000000 := rfl
  have hBridge26 : ((q11EdgeS002G032082P08U ^ 2) + (q11EdgeS002G032082Y ^ 2)) = q11EdgeS002G032082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G032082P08AtanArgument_exact : q11EdgeS002G032082P08U / q11EdgeS002G032082Y = q11EdgeS002G032082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G032082P08U = N3.frac (5729615310698749089791) (5037412290602236045000) := rfl
  have hBridge2 : q11EdgeS002G032082Y = N3.frac (198087754870000000) (1007482458120447209) := rfl
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (198087754870000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5729615310698749089791 : Int) * 1007482458120447209 * (990438774350000000000 : Int) = (5729615310698749089791 : Int) * 5037412290602236045000 * (198087754870000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G032082P08U / q11EdgeS002G032082Y) = N3.frac (5729615310698749089791) (990438774350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G032082P08AtanArgument = N3.frac (5729615310698749089791) (990438774350000000000) := rfl
  have hInt10 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5729615310698749089791 : Int) * 990438774350000000000 = (5729615310698749089791 : Int) * 990438774350000000000 := rfl
  have hBridge13 : (q11EdgeS002G032082P08U / q11EdgeS002G032082Y) = q11EdgeS002G032082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G032082P08LogK : Int := 0
def q11EdgeS002G032082P08LogDown : Rat := ((732475457501 : Rat) / 549755813888)
def q11EdgeS002G032082P08LogUp : Rat := ((1464950915003 : Rat) / 1099511627776)
def q11EdgeS002G032082P08LogY : Rat := ((182719643613 : Rat) / 1282231271389)
theorem q11EdgeS002G032082P08LogK_exact : logRed q11EdgeS002G032082P08LogArgument = q11EdgeS002G032082P08LogK := by
  have hBridge1 : q11EdgeS002G032082P08LogArgument = N3.frac (33809460574329453283840906890903750980423681) (25375522585510466609490674353897242025000000) := rfl
  have hInt2 : (25375522585510466609490674353897242025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8931047051126251421049044419092605094246721 : Int) * 33809460574329453283840906890903750980423681 + (-11899415357654596585442385297757052513076085 : Int) * 25375522585510466609490674353897242025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G032082P08LogArgument.num = (33809460574329453283840906890903750980423681 : Int) ∧ q11EdgeS002G032082P08LogArgument.den = (25375522585510466609490674353897242025000000 : Nat) := N3.canonical hInt2 (8931047051126251421049044419092605094246721) (-11899415357654596585442385297757052513076085) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33809460574329453283840906890903750980423681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33809460574329453283840906890903750980423681 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33809460574329453283840906890903750980423681 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25375522585510466609490674353897242025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25375522585510466609490674353897242025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25375522585510466609490674353897242025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33809460574329453283840906890903750980423681 : Int) * 1 * (25375522585510466609490674353897242025000000 : Int) = (33809460574329453283840906890903750980423681 : Int) * 25375522585510466609490674353897242025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G032082P08LogArgument / pow2z (0 : Int)) = N3.frac (33809460574329453283840906890903750980423681) (25375522585510466609490674353897242025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25375522585510466609490674353897242025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25375522585510466609490674353897242024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (33809460574329453283840906890903750980423681 : Int) * 3 ≤ (4 : Int) * 25375522585510466609490674353897242025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73708619053506586439976742877715158728957 rfl
  have hBridge42 : (q11EdgeS002G032082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25375522585510466609490674353897242025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25375522585510466609490674353897242024999999 rfl
  have hInt45 : (2 : Int) * 25375522585510466609490674353897242025000000 ≤ (33809460574329453283840906890903750980423681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50677336551967426632541371964916768891271043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G032082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G032082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G032082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33809460574329453283840906890903750980423681 : Int) - (Nat.log2 25375522585510466609490674353897242025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G032082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS002G032082P08LogDown_exact : rdn (q11EdgeS002G032082P08LogArgument / pow2z q11EdgeS002G032082P08LogK) = q11EdgeS002G032082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G032082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G032082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G032082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P08LogArgument = N3.frac (33809460574329453283840906890903750980423681) (25375522585510466609490674353897242025000000) := rfl
  have hInt10 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33809460574329453283840906890903750980423681 : Int) * 1 * (25375522585510466609490674353897242025000000 : Int) = (33809460574329453283840906890903750980423681 : Int) * 25375522585510466609490674353897242025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P08LogArgument / pow2z q11EdgeS002G032082P08LogK) = N3.frac (33809460574329453283840906890903750980423681) (25375522585510466609490674353897242025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25375522585510466609490674353897242025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1464950915002 : Int) * 25375522585510466609490674353897242025000000 ≤ (33809460574329453283840906890903750980423681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11998172994732081105858619021800047397763456 rfl
  have hInt18 : (33809460574329453283840906890903750980423681 : Int) * 1099511627776 < ((1464950915002 : Int)+1) * 25375522585510466609490674353897242025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13377349590778385503632055332097194627236543 rfl
  have hBridge19 : (rdn (q11EdgeS002G032082P08LogArgument / pow2z q11EdgeS002G032082P08LogK)) = N3.frac (1464950915002) 1099511627776 := root129_rdn_cert (1464950915002 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G032082P08LogDown = N3.frac (732475457501) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1464950915002 : Int) * 549755813888 = (732475457501 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G032082P08LogArgument / pow2z q11EdgeS002G032082P08LogK)) = q11EdgeS002G032082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G032082P08LogUp_exact : rup (q11EdgeS002G032082P08LogArgument / pow2z q11EdgeS002G032082P08LogK) = q11EdgeS002G032082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G032082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G032082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G032082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P08LogArgument = N3.frac (33809460574329453283840906890903750980423681) (25375522585510466609490674353897242025000000) := rfl
  have hInt10 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33809460574329453283840906890903750980423681 : Int) * 1 * (25375522585510466609490674353897242025000000 : Int) = (33809460574329453283840906890903750980423681 : Int) * 25375522585510466609490674353897242025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P08LogArgument / pow2z q11EdgeS002G032082P08LogK) = N3.frac (33809460574329453283840906890903750980423681) (25375522585510466609490674353897242025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25375522585510466609490674353897242025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1464950915003 : Int)-1) * 25375522585510466609490674353897242025000000 < (33809460574329453283840906890903750980423681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11998172994732081105858619021800047397763455 rfl
  have hInt18 : (33809460574329453283840906890903750980423681 : Int) * 1099511627776 ≤ (1464950915003 : Int) * 25375522585510466609490674353897242025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13377349590778385503632055332097194627236544 rfl
  have hBridge19 : (rup (q11EdgeS002G032082P08LogArgument / pow2z q11EdgeS002G032082P08LogK)) = N3.frac (1464950915003) 1099511627776 := root129_rup_cert (1464950915003 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G032082P08LogUp = N3.frac (1464950915003) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1464950915003 : Int) * 1099511627776 = (1464950915003 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G032082P08LogArgument / pow2z q11EdgeS002G032082P08LogK)) = q11EdgeS002G032082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G032082P08LogY_exact : logCoordinate q11EdgeS002G032082P08LogDown = q11EdgeS002G032082P08LogY := by
  have hBridge1 : q11EdgeS002G032082P08LogDown = N3.frac (732475457501) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((732475457501 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (182719643613 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G032082P08LogDown - (1 : Rat)) = N3.frac (182719643613) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((732475457501 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1282231271389 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G032082P08LogDown + (1 : Rat)) = N3.frac (1282231271389) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1282231271389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1282231271389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (182719643613 : Int) * 549755813888 * (1282231271389 : Int) = (182719643613 : Int) * 549755813888 * (1282231271389 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G032082P08LogDown - (1 : Rat)) / (q11EdgeS002G032082P08LogDown + (1 : Rat))) = N3.frac (182719643613) (1282231271389) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G032082P08LogDown = ((q11EdgeS002G032082P08LogDown - (1 : Rat)) / (q11EdgeS002G032082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G032082P08LogDown = N3.frac (182719643613) (1282231271389) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G032082P08LogY = N3.frac (182719643613) (1282231271389) := rfl
  have hInt23 : (1282231271389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1282231271389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (182719643613 : Int) * 1282231271389 = (182719643613 : Int) * 1282231271389 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G032082P08LogDown = q11EdgeS002G032082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G032082P08LogH0 : Rat := ((4656828591823704429325758686777792158661285894963045796936309549283557585440201074930695785961255632150975866754960440100332 : Rat) / 4625134569202738971119950955260609791790034882686277330607858974630250951949562615203424812429372964741572833422921726481385)
def q11EdgeS002G032082P08LogH1 : Rat := ((2847922319945828103699566119154943066125066581095788578779732949666983773776596149588260595766650689 : Rat) / 8439425798979201745938789018054473470748886228447070919705750111532144777224480641214751915780051555)
def q11EdgeS002G032082P08LogH2 : Rat := ((347250336912277176285494401973939967481749627793928368539504739479915474272 : Rat) / 1711035088115957771302797320718700534375370888771931604194088959106303416985)
def q11EdgeS002G032082P08LogH3 : Rat := ((30211756838757390395021619516988700422721066489575 : Rat) / 208140303084465685201817925469405670083853361160157)
def q11EdgeS002G032082P08LogH4 : Rat := ((18385765580064920655126452 : Rat) / 162767586299457285628942779)
def q11EdgeS002G032082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G032082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G032082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G032082P08LogP1 : Rat := ((33386468162061731693769 : Rat) / 1644117033327851369989321)
def q11EdgeS002G032082P08LogP2 : Rat := ((1114656256336361664701213915367171589593425361 : Rat) / 2703120819278775132491141889213060650439654041041)
def q11EdgeS002G032082P08LogP3 : Rat := ((37214435613816859100138253872302403210257834059314314763601010275609 : Rat) / 4444246982119370834552720313555066323052911399407614556348283010665723161)
def q11EdgeS002G032082P08LogP4 : Rat := ((1242458569789792803788704092597116554008967119018314988537494495498759416854690917077980321 : Rat) / 7306862163618356489990293522125085256059641756231230233511471958036488984609939949103681312363681)
def q11EdgeS002G032082P08LogP5 : Rat := ((41481303482967671548219215366798175907449096400614320167165683713994362936687477048615250855193243655468980319849 : Rat) / 12013336543383737587324547935741843615039051643340980079500932401637015459609253545982921590725644064263825541358238250601)
def q11EdgeS002G032082P08LogP6 : Rat := ((1384914218054920586543643595047570094534029359619925238807310100452270304908907084820298633732974834252119513307900428382721606140320881 : Rat) / 19751331238077135266413746542956207319976596315094064912426266764620865478312992583393161866050177857455932259221429554898243265122776547091831921)
theorem q11EdgeS002G032082P08LogH6_exact : hsum (q11EdgeS002G032082P08LogY ^ 2) 6 0 = q11EdgeS002G032082P08LogH6 := by
  have hBridge1 : q11EdgeS002G032082P08LogY = N3.frac (182719643613) (1282231271389) := rfl
  have hInt2 : (1282231271389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282231271389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1644117033327851369989321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182719643613 : Int) * (182719643613 : Int) * (1644117033327851369989321 : Int) = (33386468162061731693769 : Int) * 1282231271389 * 1282231271389 := rfl
  have hBridge6 : (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogY) = N3.frac (33386468162061731693769) (1644117033327851369989321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P08LogY ^ 2) = (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogY) := pow_two q11EdgeS002G032082P08LogY
  have hBridge8 : (q11EdgeS002G032082P08LogY ^ 2) = N3.frac (33386468162061731693769) (1644117033327851369989321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G032082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G032082P08LogH5_exact : hsum (q11EdgeS002G032082P08LogY ^ 2) 5 1 = q11EdgeS002G032082P08LogH5 := by
  have hBridge1 : q11EdgeS002G032082P08LogY = N3.frac (182719643613) (1282231271389) := rfl
  have hInt2 : (1282231271389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282231271389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1644117033327851369989321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182719643613 : Int) * (182719643613 : Int) * (1644117033327851369989321 : Int) = (33386468162061731693769 : Int) * 1282231271389 * 1282231271389 := rfl
  have hBridge6 : (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogY) = N3.frac (33386468162061731693769) (1644117033327851369989321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P08LogY ^ 2) = (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogY) := pow_two q11EdgeS002G032082P08LogY
  have hBridge8 : (q11EdgeS002G032082P08LogY ^ 2) = N3.frac (33386468162061731693769) (1644117033327851369989321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1644117033327851369989321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33386468162061731693769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1644117033327851369989321 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G032082P08LogY ^ 2) * q11EdgeS002G032082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G032082P08LogY ^ 2) * q11EdgeS002G032082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G032082P08LogY ^ 2) * q11EdgeS002G032082P08LogH6)) = q11EdgeS002G032082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P08LogY ^ 2) 5 0 q11EdgeS002G032082P08LogH6 q11EdgeS002G032082P08LogH5 q11EdgeS002G032082P08LogH6_exact hBridge32
theorem q11EdgeS002G032082P08LogH4_exact : hsum (q11EdgeS002G032082P08LogY ^ 2) 4 2 = q11EdgeS002G032082P08LogH4 := by
  have hBridge1 : q11EdgeS002G032082P08LogY = N3.frac (182719643613) (1282231271389) := rfl
  have hInt2 : (1282231271389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282231271389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1644117033327851369989321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182719643613 : Int) * (182719643613 : Int) * (1644117033327851369989321 : Int) = (33386468162061731693769 : Int) * 1282231271389 * 1282231271389 := rfl
  have hBridge6 : (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogY) = N3.frac (33386468162061731693769) (1644117033327851369989321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P08LogY ^ 2) = (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogY) := pow_two q11EdgeS002G032082P08LogY
  have hBridge8 : (q11EdgeS002G032082P08LogY ^ 2) = N3.frac (33386468162061731693769) (1644117033327851369989321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P08LogH4 = N3.frac (18385765580064920655126452) (162767586299457285628942779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1644117033327851369989321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18085287366606365069882531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33386468162061731693769 : Int) * (1 : Int) * (18085287366606365069882531 : Int) = (33386468162061731693769 : Int) * 1644117033327851369989321 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G032082P08LogY ^ 2) * q11EdgeS002G032082P08LogH5) = N3.frac (33386468162061731693769) (18085287366606365069882531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18085287366606365069882531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (162767586299457285628942779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18085287366606365069882531 + (33386468162061731693769 : Int) * 9) * (162767586299457285628942779 : Int) = (18385765580064920655126452 : Int) * 9 * 18085287366606365069882531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G032082P08LogY ^ 2) * q11EdgeS002G032082P08LogH5)) = N3.frac (18385765580064920655126452) (162767586299457285628942779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (162767586299457285628942779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (162767586299457285628942779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18385765580064920655126452 : Int) * 162767586299457285628942779 = (18385765580064920655126452 : Int) * 162767586299457285628942779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G032082P08LogY ^ 2) * q11EdgeS002G032082P08LogH5)) = q11EdgeS002G032082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P08LogY ^ 2) 4 1 q11EdgeS002G032082P08LogH5 q11EdgeS002G032082P08LogH4 q11EdgeS002G032082P08LogH5_exact hBridge32
theorem q11EdgeS002G032082P08LogH3_exact : hsum (q11EdgeS002G032082P08LogY ^ 2) 3 3 = q11EdgeS002G032082P08LogH3 := by
  have hBridge1 : q11EdgeS002G032082P08LogY = N3.frac (182719643613) (1282231271389) := rfl
  have hInt2 : (1282231271389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282231271389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1644117033327851369989321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182719643613 : Int) * (182719643613 : Int) * (1644117033327851369989321 : Int) = (33386468162061731693769 : Int) * 1282231271389 * 1282231271389 := rfl
  have hBridge6 : (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogY) = N3.frac (33386468162061731693769) (1644117033327851369989321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P08LogY ^ 2) = (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogY) := pow_two q11EdgeS002G032082P08LogY
  have hBridge8 : (q11EdgeS002G032082P08LogY ^ 2) = N3.frac (33386468162061731693769) (1644117033327851369989321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P08LogH3 = N3.frac (30211756838757390395021619516988700422721066489575) (208140303084465685201817925469405670083853361160157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P08LogH4 = N3.frac (18385765580064920655126452) (162767586299457285628942779) := rfl
  have hInt19 : (1644117033327851369989321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (162767586299457285628942779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29734329012066526457402560781343667154836194451451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33386468162061731693769 : Int) * (18385765580064920655126452 : Int) * (29734329012066526457402560781343667154836194451451 : Int) = (68203975241551991088436962235004752554981719732 : Int) * 1644117033327851369989321 * 162767586299457285628942779 := rfl
  have hBridge23 : ((q11EdgeS002G032082P08LogY ^ 2) * q11EdgeS002G032082P08LogH4) = N3.frac (68203975241551991088436962235004752554981719732) (29734329012066526457402560781343667154836194451451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29734329012066526457402560781343667154836194451451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (208140303084465685201817925469405670083853361160157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29734329012066526457402560781343667154836194451451 + (68203975241551991088436962235004752554981719732 : Int) * 7) * (208140303084465685201817925469405670083853361160157 : Int) = (30211756838757390395021619516988700422721066489575 : Int) * 7 * 29734329012066526457402560781343667154836194451451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G032082P08LogY ^ 2) * q11EdgeS002G032082P08LogH4)) = N3.frac (30211756838757390395021619516988700422721066489575) (208140303084465685201817925469405670083853361160157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (208140303084465685201817925469405670083853361160157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (208140303084465685201817925469405670083853361160157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30211756838757390395021619516988700422721066489575 : Int) * 208140303084465685201817925469405670083853361160157 = (30211756838757390395021619516988700422721066489575 : Int) * 208140303084465685201817925469405670083853361160157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G032082P08LogY ^ 2) * q11EdgeS002G032082P08LogH4)) = q11EdgeS002G032082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P08LogY ^ 2) 3 2 q11EdgeS002G032082P08LogH4 q11EdgeS002G032082P08LogH3 q11EdgeS002G032082P08LogH4_exact hBridge32
theorem q11EdgeS002G032082P08LogH2_exact : hsum (q11EdgeS002G032082P08LogY ^ 2) 2 4 = q11EdgeS002G032082P08LogH2 := by
  have hBridge1 : q11EdgeS002G032082P08LogY = N3.frac (182719643613) (1282231271389) := rfl
  have hInt2 : (1282231271389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282231271389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1644117033327851369989321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182719643613 : Int) * (182719643613 : Int) * (1644117033327851369989321 : Int) = (33386468162061731693769 : Int) * 1282231271389 * 1282231271389 := rfl
  have hBridge6 : (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogY) = N3.frac (33386468162061731693769) (1644117033327851369989321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P08LogY ^ 2) = (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogY) := pow_two q11EdgeS002G032082P08LogY
  have hBridge8 : (q11EdgeS002G032082P08LogY ^ 2) = N3.frac (33386468162061731693769) (1644117033327851369989321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P08LogH2 = N3.frac (347250336912277176285494401973939967481749627793928368539504739479915474272) (1711035088115957771302797320718700534375370888771931604194088959106303416985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P08LogH3 = N3.frac (30211756838757390395021619516988700422721066489575) (208140303084465685201817925469405670083853361160157) := rfl
  have hInt19 : (1644117033327851369989321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (208140303084465685201817925469405670083853361160157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (342207017623191554260559464143740106875074177754386320838817791821260683397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33386468162061731693769 : Int) * (30211756838757390395021619516988700422721066489575 : Int) * (342207017623191554260559464143740106875074177754386320838817791821260683397 : Int) = (1008663857817124404986987566039972121335090007908409540137389531730958175 : Int) * 1644117033327851369989321 * 208140303084465685201817925469405670083853361160157 := rfl
  have hBridge23 : ((q11EdgeS002G032082P08LogY ^ 2) * q11EdgeS002G032082P08LogH3) = N3.frac (1008663857817124404986987566039972121335090007908409540137389531730958175) (342207017623191554260559464143740106875074177754386320838817791821260683397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (342207017623191554260559464143740106875074177754386320838817791821260683397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1711035088115957771302797320718700534375370888771931604194088959106303416985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 342207017623191554260559464143740106875074177754386320838817791821260683397 + (1008663857817124404986987566039972121335090007908409540137389531730958175 : Int) * 5) * (1711035088115957771302797320718700534375370888771931604194088959106303416985 : Int) = (347250336912277176285494401973939967481749627793928368539504739479915474272 : Int) * 5 * 342207017623191554260559464143740106875074177754386320838817791821260683397 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G032082P08LogY ^ 2) * q11EdgeS002G032082P08LogH3)) = N3.frac (347250336912277176285494401973939967481749627793928368539504739479915474272) (1711035088115957771302797320718700534375370888771931604194088959106303416985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1711035088115957771302797320718700534375370888771931604194088959106303416985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1711035088115957771302797320718700534375370888771931604194088959106303416985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (347250336912277176285494401973939967481749627793928368539504739479915474272 : Int) * 1711035088115957771302797320718700534375370888771931604194088959106303416985 = (347250336912277176285494401973939967481749627793928368539504739479915474272 : Int) * 1711035088115957771302797320718700534375370888771931604194088959106303416985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G032082P08LogY ^ 2) * q11EdgeS002G032082P08LogH3)) = q11EdgeS002G032082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P08LogY ^ 2) 2 3 q11EdgeS002G032082P08LogH3 q11EdgeS002G032082P08LogH2 q11EdgeS002G032082P08LogH3_exact hBridge32
theorem q11EdgeS002G032082P08LogH1_exact : hsum (q11EdgeS002G032082P08LogY ^ 2) 1 5 = q11EdgeS002G032082P08LogH1 := by
  have hBridge1 : q11EdgeS002G032082P08LogY = N3.frac (182719643613) (1282231271389) := rfl
  have hInt2 : (1282231271389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282231271389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1644117033327851369989321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182719643613 : Int) * (182719643613 : Int) * (1644117033327851369989321 : Int) = (33386468162061731693769 : Int) * 1282231271389 * 1282231271389 := rfl
  have hBridge6 : (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogY) = N3.frac (33386468162061731693769) (1644117033327851369989321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P08LogY ^ 2) = (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogY) := pow_two q11EdgeS002G032082P08LogY
  have hBridge8 : (q11EdgeS002G032082P08LogY ^ 2) = N3.frac (33386468162061731693769) (1644117033327851369989321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P08LogH1 = N3.frac (2847922319945828103699566119154943066125066581095788578779732949666983773776596149588260595766650689) (8439425798979201745938789018054473470748886228447070919705750111532144777224480641214751915780051555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P08LogH2 = N3.frac (347250336912277176285494401973939967481749627793928368539504739479915474272) (1711035088115957771302797320718700534375370888771931604194088959106303416985) := rfl
  have hInt19 : (1644117033327851369989321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1711035088115957771302797320718700534375370888771931604194088959106303416985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2813141932993067248646263006018157823582962076149023639901916703844048259074826880404917305260017185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33386468162061731693769 : Int) * (347250336912277176285494401973939967481749627793928368539504739479915474272 : Int) * (2813141932993067248646263006018157823582962076149023639901916703844048259074826880404917305260017185 : Int) = (11593462317586951684434371045595080847368168315588312959272081940978504900589756394447763502211168 : Int) * 1644117033327851369989321 * 1711035088115957771302797320718700534375370888771931604194088959106303416985 := rfl
  have hBridge23 : ((q11EdgeS002G032082P08LogY ^ 2) * q11EdgeS002G032082P08LogH2) = N3.frac (11593462317586951684434371045595080847368168315588312959272081940978504900589756394447763502211168) (2813141932993067248646263006018157823582962076149023639901916703844048259074826880404917305260017185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2813141932993067248646263006018157823582962076149023639901916703844048259074826880404917305260017185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8439425798979201745938789018054473470748886228447070919705750111532144777224480641214751915780051555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2813141932993067248646263006018157823582962076149023639901916703844048259074826880404917305260017185 + (11593462317586951684434371045595080847368168315588312959272081940978504900589756394447763502211168 : Int) * 3) * (8439425798979201745938789018054473470748886228447070919705750111532144777224480641214751915780051555 : Int) = (2847922319945828103699566119154943066125066581095788578779732949666983773776596149588260595766650689 : Int) * 3 * 2813141932993067248646263006018157823582962076149023639901916703844048259074826880404917305260017185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G032082P08LogY ^ 2) * q11EdgeS002G032082P08LogH2)) = N3.frac (2847922319945828103699566119154943066125066581095788578779732949666983773776596149588260595766650689) (8439425798979201745938789018054473470748886228447070919705750111532144777224480641214751915780051555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8439425798979201745938789018054473470748886228447070919705750111532144777224480641214751915780051555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8439425798979201745938789018054473470748886228447070919705750111532144777224480641214751915780051555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2847922319945828103699566119154943066125066581095788578779732949666983773776596149588260595766650689 : Int) * 8439425798979201745938789018054473470748886228447070919705750111532144777224480641214751915780051555 = (2847922319945828103699566119154943066125066581095788578779732949666983773776596149588260595766650689 : Int) * 8439425798979201745938789018054473470748886228447070919705750111532144777224480641214751915780051555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G032082P08LogY ^ 2) * q11EdgeS002G032082P08LogH2)) = q11EdgeS002G032082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P08LogY ^ 2) 1 4 q11EdgeS002G032082P08LogH2 q11EdgeS002G032082P08LogH1 q11EdgeS002G032082P08LogH2_exact hBridge32
theorem q11EdgeS002G032082P08LogH0_exact : hsum (q11EdgeS002G032082P08LogY ^ 2) 0 6 = q11EdgeS002G032082P08LogH0 := by
  have hBridge1 : q11EdgeS002G032082P08LogY = N3.frac (182719643613) (1282231271389) := rfl
  have hInt2 : (1282231271389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282231271389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1644117033327851369989321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182719643613 : Int) * (182719643613 : Int) * (1644117033327851369989321 : Int) = (33386468162061731693769 : Int) * 1282231271389 * 1282231271389 := rfl
  have hBridge6 : (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogY) = N3.frac (33386468162061731693769) (1644117033327851369989321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P08LogY ^ 2) = (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogY) := pow_two q11EdgeS002G032082P08LogY
  have hBridge8 : (q11EdgeS002G032082P08LogY ^ 2) = N3.frac (33386468162061731693769) (1644117033327851369989321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P08LogH0 = N3.frac (4656828591823704429325758686777792158661285894963045796936309549283557585440201074930695785961255632150975866754960440100332) (4625134569202738971119950955260609791790034882686277330607858974630250951949562615203424812429372964741572833422921726481385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P08LogH1 = N3.frac (2847922319945828103699566119154943066125066581095788578779732949666983773776596149588260595766650689) (8439425798979201745938789018054473470748886228447070919705750111532144777224480641214751915780051555) := rfl
  have hInt19 : (1644117033327851369989321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8439425798979201745938789018054473470748886228447070919705750111532144777224480641214751915780051555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4625134569202738971119950955260609791790034882686277330607858974630250951949562615203424812429372964741572833422921726481385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33386468162061731693769 : Int) * (2847922319945828103699566119154943066125066581095788578779732949666983773776596149588260595766650689 : Int) * (4625134569202738971119950955260609791790034882686277330607858974630250951949562615203424812429372964741572833422921726481385 : Int) = (31694022620965458205807731517182366871251012276768466328450574653306633490638459727270973531882667409403033332038713618947 : Int) * 1644117033327851369989321 * 8439425798979201745938789018054473470748886228447070919705750111532144777224480641214751915780051555 := rfl
  have hBridge23 : ((q11EdgeS002G032082P08LogY ^ 2) * q11EdgeS002G032082P08LogH1) = N3.frac (31694022620965458205807731517182366871251012276768466328450574653306633490638459727270973531882667409403033332038713618947) (4625134569202738971119950955260609791790034882686277330607858974630250951949562615203424812429372964741572833422921726481385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4625134569202738971119950955260609791790034882686277330607858974630250951949562615203424812429372964741572833422921726481385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4625134569202738971119950955260609791790034882686277330607858974630250951949562615203424812429372964741572833422921726481385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4625134569202738971119950955260609791790034882686277330607858974630250951949562615203424812429372964741572833422921726481385 + (31694022620965458205807731517182366871251012276768466328450574653306633490638459727270973531882667409403033332038713618947 : Int) * 1) * (4625134569202738971119950955260609791790034882686277330607858974630250951949562615203424812429372964741572833422921726481385 : Int) = (4656828591823704429325758686777792158661285894963045796936309549283557585440201074930695785961255632150975866754960440100332 : Int) * 1 * 4625134569202738971119950955260609791790034882686277330607858974630250951949562615203424812429372964741572833422921726481385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G032082P08LogY ^ 2) * q11EdgeS002G032082P08LogH1)) = N3.frac (4656828591823704429325758686777792158661285894963045796936309549283557585440201074930695785961255632150975866754960440100332) (4625134569202738971119950955260609791790034882686277330607858974630250951949562615203424812429372964741572833422921726481385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4625134569202738971119950955260609791790034882686277330607858974630250951949562615203424812429372964741572833422921726481385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4625134569202738971119950955260609791790034882686277330607858974630250951949562615203424812429372964741572833422921726481385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4656828591823704429325758686777792158661285894963045796936309549283557585440201074930695785961255632150975866754960440100332 : Int) * 4625134569202738971119950955260609791790034882686277330607858974630250951949562615203424812429372964741572833422921726481385 = (4656828591823704429325758686777792158661285894963045796936309549283557585440201074930695785961255632150975866754960440100332 : Int) * 4625134569202738971119950955260609791790034882686277330607858974630250951949562615203424812429372964741572833422921726481385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G032082P08LogY ^ 2) * q11EdgeS002G032082P08LogH1)) = q11EdgeS002G032082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P08LogY ^ 2) 0 5 q11EdgeS002G032082P08LogH1 q11EdgeS002G032082P08LogH0 q11EdgeS002G032082P08LogH1_exact hBridge32
theorem q11EdgeS002G032082P08LogP0_exact : (q11EdgeS002G032082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G032082P08LogP0 := by
  have hBridge1 : q11EdgeS002G032082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G032082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G032082P08LogP1_exact : (q11EdgeS002G032082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G032082P08LogP1 := by
  have hBridge1 : q11EdgeS002G032082P08LogP1 = N3.frac (33386468162061731693769) (1644117033327851369989321) := rfl
  have hBridge2 : q11EdgeS002G032082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G032082P08LogY = N3.frac (182719643613) (1282231271389) := rfl
  have hInt4 : (1282231271389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282231271389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1644117033327851369989321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182719643613 : Int) * (182719643613 : Int) * (1644117033327851369989321 : Int) = (33386468162061731693769 : Int) * 1282231271389 * 1282231271389 := rfl
  have hBridge8 : (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogY) = N3.frac (33386468162061731693769) (1644117033327851369989321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P08LogY ^ 2) = (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogY) := pow_two q11EdgeS002G032082P08LogY
  have hBridge10 : (q11EdgeS002G032082P08LogY ^ 2) = N3.frac (33386468162061731693769) (1644117033327851369989321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1644117033327851369989321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1644117033327851369989321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33386468162061731693769 : Int) * (1644117033327851369989321 : Int) = (33386468162061731693769 : Int) * 1 * 1644117033327851369989321 := rfl
  have hBridge15 : (q11EdgeS002G032082P08LogP0 * (q11EdgeS002G032082P08LogY ^ 2)) = N3.frac (33386468162061731693769) (1644117033327851369989321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1644117033327851369989321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1644117033327851369989321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33386468162061731693769 : Int) * 1644117033327851369989321 = (33386468162061731693769 : Int) * 1644117033327851369989321 := rfl
  have hBridge19 : (q11EdgeS002G032082P08LogP0 * (q11EdgeS002G032082P08LogY ^ 2)) = q11EdgeS002G032082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P08LogY ^ 2) 0 q11EdgeS002G032082P08LogP0 q11EdgeS002G032082P08LogP1 q11EdgeS002G032082P08LogP0_exact hBridge19
theorem q11EdgeS002G032082P08LogP2_exact : (q11EdgeS002G032082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G032082P08LogP2 := by
  have hBridge1 : q11EdgeS002G032082P08LogP2 = N3.frac (1114656256336361664701213915367171589593425361) (2703120819278775132491141889213060650439654041041) := rfl
  have hBridge2 : q11EdgeS002G032082P08LogP1 = N3.frac (33386468162061731693769) (1644117033327851369989321) := rfl
  have hBridge3 : q11EdgeS002G032082P08LogY = N3.frac (182719643613) (1282231271389) := rfl
  have hInt4 : (1282231271389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282231271389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1644117033327851369989321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182719643613 : Int) * (182719643613 : Int) * (1644117033327851369989321 : Int) = (33386468162061731693769 : Int) * 1282231271389 * 1282231271389 := rfl
  have hBridge8 : (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogY) = N3.frac (33386468162061731693769) (1644117033327851369989321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P08LogY ^ 2) = (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogY) := pow_two q11EdgeS002G032082P08LogY
  have hBridge10 : (q11EdgeS002G032082P08LogY ^ 2) = N3.frac (33386468162061731693769) (1644117033327851369989321) := hBridge9.trans hBridge8
  have hInt11 : (1644117033327851369989321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1644117033327851369989321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2703120819278775132491141889213060650439654041041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33386468162061731693769 : Int) * (33386468162061731693769 : Int) * (2703120819278775132491141889213060650439654041041 : Int) = (1114656256336361664701213915367171589593425361 : Int) * 1644117033327851369989321 * 1644117033327851369989321 := rfl
  have hBridge15 : (q11EdgeS002G032082P08LogP1 * (q11EdgeS002G032082P08LogY ^ 2)) = N3.frac (1114656256336361664701213915367171589593425361) (2703120819278775132491141889213060650439654041041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2703120819278775132491141889213060650439654041041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2703120819278775132491141889213060650439654041041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1114656256336361664701213915367171589593425361 : Int) * 2703120819278775132491141889213060650439654041041 = (1114656256336361664701213915367171589593425361 : Int) * 2703120819278775132491141889213060650439654041041 := rfl
  have hBridge19 : (q11EdgeS002G032082P08LogP1 * (q11EdgeS002G032082P08LogY ^ 2)) = q11EdgeS002G032082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P08LogY ^ 2) 1 q11EdgeS002G032082P08LogP1 q11EdgeS002G032082P08LogP2 q11EdgeS002G032082P08LogP1_exact hBridge19
theorem q11EdgeS002G032082P08LogP3_exact : (q11EdgeS002G032082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G032082P08LogP3 := by
  have hBridge1 : q11EdgeS002G032082P08LogP3 = N3.frac (37214435613816859100138253872302403210257834059314314763601010275609) (4444246982119370834552720313555066323052911399407614556348283010665723161) := rfl
  have hBridge2 : q11EdgeS002G032082P08LogP2 = N3.frac (1114656256336361664701213915367171589593425361) (2703120819278775132491141889213060650439654041041) := rfl
  have hBridge3 : q11EdgeS002G032082P08LogY = N3.frac (182719643613) (1282231271389) := rfl
  have hInt4 : (1282231271389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282231271389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1644117033327851369989321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182719643613 : Int) * (182719643613 : Int) * (1644117033327851369989321 : Int) = (33386468162061731693769 : Int) * 1282231271389 * 1282231271389 := rfl
  have hBridge8 : (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogY) = N3.frac (33386468162061731693769) (1644117033327851369989321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P08LogY ^ 2) = (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogY) := pow_two q11EdgeS002G032082P08LogY
  have hBridge10 : (q11EdgeS002G032082P08LogY ^ 2) = N3.frac (33386468162061731693769) (1644117033327851369989321) := hBridge9.trans hBridge8
  have hInt11 : (2703120819278775132491141889213060650439654041041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1644117033327851369989321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4444246982119370834552720313555066323052911399407614556348283010665723161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1114656256336361664701213915367171589593425361 : Int) * (33386468162061731693769 : Int) * (4444246982119370834552720313555066323052911399407614556348283010665723161 : Int) = (37214435613816859100138253872302403210257834059314314763601010275609 : Int) * 2703120819278775132491141889213060650439654041041 * 1644117033327851369989321 := rfl
  have hBridge15 : (q11EdgeS002G032082P08LogP2 * (q11EdgeS002G032082P08LogY ^ 2)) = N3.frac (37214435613816859100138253872302403210257834059314314763601010275609) (4444246982119370834552720313555066323052911399407614556348283010665723161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4444246982119370834552720313555066323052911399407614556348283010665723161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4444246982119370834552720313555066323052911399407614556348283010665723161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37214435613816859100138253872302403210257834059314314763601010275609 : Int) * 4444246982119370834552720313555066323052911399407614556348283010665723161 = (37214435613816859100138253872302403210257834059314314763601010275609 : Int) * 4444246982119370834552720313555066323052911399407614556348283010665723161 := rfl
  have hBridge19 : (q11EdgeS002G032082P08LogP2 * (q11EdgeS002G032082P08LogY ^ 2)) = q11EdgeS002G032082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P08LogY ^ 2) 2 q11EdgeS002G032082P08LogP2 q11EdgeS002G032082P08LogP3 q11EdgeS002G032082P08LogP2_exact hBridge19
theorem q11EdgeS002G032082P08LogP4_exact : (q11EdgeS002G032082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G032082P08LogP4 := by
  have hBridge1 : q11EdgeS002G032082P08LogP4 = N3.frac (1242458569789792803788704092597116554008967119018314988537494495498759416854690917077980321) (7306862163618356489990293522125085256059641756231230233511471958036488984609939949103681312363681) := rfl
  have hBridge2 : q11EdgeS002G032082P08LogP3 = N3.frac (37214435613816859100138253872302403210257834059314314763601010275609) (4444246982119370834552720313555066323052911399407614556348283010665723161) := rfl
  have hBridge3 : q11EdgeS002G032082P08LogY = N3.frac (182719643613) (1282231271389) := rfl
  have hInt4 : (1282231271389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282231271389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1644117033327851369989321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182719643613 : Int) * (182719643613 : Int) * (1644117033327851369989321 : Int) = (33386468162061731693769 : Int) * 1282231271389 * 1282231271389 := rfl
  have hBridge8 : (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogY) = N3.frac (33386468162061731693769) (1644117033327851369989321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P08LogY ^ 2) = (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogY) := pow_two q11EdgeS002G032082P08LogY
  have hBridge10 : (q11EdgeS002G032082P08LogY ^ 2) = N3.frac (33386468162061731693769) (1644117033327851369989321) := hBridge9.trans hBridge8
  have hInt11 : (4444246982119370834552720313555066323052911399407614556348283010665723161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1644117033327851369989321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7306862163618356489990293522125085256059641756231230233511471958036488984609939949103681312363681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37214435613816859100138253872302403210257834059314314763601010275609 : Int) * (33386468162061731693769 : Int) * (7306862163618356489990293522125085256059641756231230233511471958036488984609939949103681312363681 : Int) = (1242458569789792803788704092597116554008967119018314988537494495498759416854690917077980321 : Int) * 4444246982119370834552720313555066323052911399407614556348283010665723161 * 1644117033327851369989321 := rfl
  have hBridge15 : (q11EdgeS002G032082P08LogP3 * (q11EdgeS002G032082P08LogY ^ 2)) = N3.frac (1242458569789792803788704092597116554008967119018314988537494495498759416854690917077980321) (7306862163618356489990293522125085256059641756231230233511471958036488984609939949103681312363681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7306862163618356489990293522125085256059641756231230233511471958036488984609939949103681312363681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7306862163618356489990293522125085256059641756231230233511471958036488984609939949103681312363681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1242458569789792803788704092597116554008967119018314988537494495498759416854690917077980321 : Int) * 7306862163618356489990293522125085256059641756231230233511471958036488984609939949103681312363681 = (1242458569789792803788704092597116554008967119018314988537494495498759416854690917077980321 : Int) * 7306862163618356489990293522125085256059641756231230233511471958036488984609939949103681312363681 := rfl
  have hBridge19 : (q11EdgeS002G032082P08LogP3 * (q11EdgeS002G032082P08LogY ^ 2)) = q11EdgeS002G032082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P08LogY ^ 2) 3 q11EdgeS002G032082P08LogP3 q11EdgeS002G032082P08LogP4 q11EdgeS002G032082P08LogP3_exact hBridge19
theorem q11EdgeS002G032082P08LogP5_exact : (q11EdgeS002G032082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G032082P08LogP5 := by
  have hBridge1 : q11EdgeS002G032082P08LogP5 = N3.frac (41481303482967671548219215366798175907449096400614320167165683713994362936687477048615250855193243655468980319849) (12013336543383737587324547935741843615039051643340980079500932401637015459609253545982921590725644064263825541358238250601) := rfl
  have hBridge2 : q11EdgeS002G032082P08LogP4 = N3.frac (1242458569789792803788704092597116554008967119018314988537494495498759416854690917077980321) (7306862163618356489990293522125085256059641756231230233511471958036488984609939949103681312363681) := rfl
  have hBridge3 : q11EdgeS002G032082P08LogY = N3.frac (182719643613) (1282231271389) := rfl
  have hInt4 : (1282231271389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282231271389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1644117033327851369989321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182719643613 : Int) * (182719643613 : Int) * (1644117033327851369989321 : Int) = (33386468162061731693769 : Int) * 1282231271389 * 1282231271389 := rfl
  have hBridge8 : (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogY) = N3.frac (33386468162061731693769) (1644117033327851369989321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P08LogY ^ 2) = (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogY) := pow_two q11EdgeS002G032082P08LogY
  have hBridge10 : (q11EdgeS002G032082P08LogY ^ 2) = N3.frac (33386468162061731693769) (1644117033327851369989321) := hBridge9.trans hBridge8
  have hInt11 : (7306862163618356489990293522125085256059641756231230233511471958036488984609939949103681312363681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1644117033327851369989321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12013336543383737587324547935741843615039051643340980079500932401637015459609253545982921590725644064263825541358238250601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1242458569789792803788704092597116554008967119018314988537494495498759416854690917077980321 : Int) * (33386468162061731693769 : Int) * (12013336543383737587324547935741843615039051643340980079500932401637015459609253545982921590725644064263825541358238250601 : Int) = (41481303482967671548219215366798175907449096400614320167165683713994362936687477048615250855193243655468980319849 : Int) * 7306862163618356489990293522125085256059641756231230233511471958036488984609939949103681312363681 * 1644117033327851369989321 := rfl
  have hBridge15 : (q11EdgeS002G032082P08LogP4 * (q11EdgeS002G032082P08LogY ^ 2)) = N3.frac (41481303482967671548219215366798175907449096400614320167165683713994362936687477048615250855193243655468980319849) (12013336543383737587324547935741843615039051643340980079500932401637015459609253545982921590725644064263825541358238250601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12013336543383737587324547935741843615039051643340980079500932401637015459609253545982921590725644064263825541358238250601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12013336543383737587324547935741843615039051643340980079500932401637015459609253545982921590725644064263825541358238250601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41481303482967671548219215366798175907449096400614320167165683713994362936687477048615250855193243655468980319849 : Int) * 12013336543383737587324547935741843615039051643340980079500932401637015459609253545982921590725644064263825541358238250601 = (41481303482967671548219215366798175907449096400614320167165683713994362936687477048615250855193243655468980319849 : Int) * 12013336543383737587324547935741843615039051643340980079500932401637015459609253545982921590725644064263825541358238250601 := rfl
  have hBridge19 : (q11EdgeS002G032082P08LogP4 * (q11EdgeS002G032082P08LogY ^ 2)) = q11EdgeS002G032082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P08LogY ^ 2) 4 q11EdgeS002G032082P08LogP4 q11EdgeS002G032082P08LogP5 q11EdgeS002G032082P08LogP4_exact hBridge19
theorem q11EdgeS002G032082P08LogP6_exact : (q11EdgeS002G032082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G032082P08LogP6 := by
  have hBridge1 : q11EdgeS002G032082P08LogP6 = N3.frac (1384914218054920586543643595047570094534029359619925238807310100452270304908907084820298633732974834252119513307900428382721606140320881) (19751331238077135266413746542956207319976596315094064912426266764620865478312992583393161866050177857455932259221429554898243265122776547091831921) := rfl
  have hBridge2 : q11EdgeS002G032082P08LogP5 = N3.frac (41481303482967671548219215366798175907449096400614320167165683713994362936687477048615250855193243655468980319849) (12013336543383737587324547935741843615039051643340980079500932401637015459609253545982921590725644064263825541358238250601) := rfl
  have hBridge3 : q11EdgeS002G032082P08LogY = N3.frac (182719643613) (1282231271389) := rfl
  have hInt4 : (1282231271389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282231271389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1644117033327851369989321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182719643613 : Int) * (182719643613 : Int) * (1644117033327851369989321 : Int) = (33386468162061731693769 : Int) * 1282231271389 * 1282231271389 := rfl
  have hBridge8 : (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogY) = N3.frac (33386468162061731693769) (1644117033327851369989321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P08LogY ^ 2) = (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogY) := pow_two q11EdgeS002G032082P08LogY
  have hBridge10 : (q11EdgeS002G032082P08LogY ^ 2) = N3.frac (33386468162061731693769) (1644117033327851369989321) := hBridge9.trans hBridge8
  have hInt11 : (12013336543383737587324547935741843615039051643340980079500932401637015459609253545982921590725644064263825541358238250601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1644117033327851369989321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19751331238077135266413746542956207319976596315094064912426266764620865478312992583393161866050177857455932259221429554898243265122776547091831921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41481303482967671548219215366798175907449096400614320167165683713994362936687477048615250855193243655468980319849 : Int) * (33386468162061731693769 : Int) * (19751331238077135266413746542956207319976596315094064912426266764620865478312992583393161866050177857455932259221429554898243265122776547091831921 : Int) = (1384914218054920586543643595047570094534029359619925238807310100452270304908907084820298633732974834252119513307900428382721606140320881 : Int) * 12013336543383737587324547935741843615039051643340980079500932401637015459609253545982921590725644064263825541358238250601 * 1644117033327851369989321 := rfl
  have hBridge15 : (q11EdgeS002G032082P08LogP5 * (q11EdgeS002G032082P08LogY ^ 2)) = N3.frac (1384914218054920586543643595047570094534029359619925238807310100452270304908907084820298633732974834252119513307900428382721606140320881) (19751331238077135266413746542956207319976596315094064912426266764620865478312992583393161866050177857455932259221429554898243265122776547091831921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19751331238077135266413746542956207319976596315094064912426266764620865478312992583393161866050177857455932259221429554898243265122776547091831921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19751331238077135266413746542956207319976596315094064912426266764620865478312992583393161866050177857455932259221429554898243265122776547091831921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1384914218054920586543643595047570094534029359619925238807310100452270304908907084820298633732974834252119513307900428382721606140320881 : Int) * 19751331238077135266413746542956207319976596315094064912426266764620865478312992583393161866050177857455932259221429554898243265122776547091831921 = (1384914218054920586543643595047570094534029359619925238807310100452270304908907084820298633732974834252119513307900428382721606140320881 : Int) * 19751331238077135266413746542956207319976596315094064912426266764620865478312992583393161866050177857455932259221429554898243265122776547091831921 := rfl
  have hBridge19 : (q11EdgeS002G032082P08LogP5 * (q11EdgeS002G032082P08LogY ^ 2)) = q11EdgeS002G032082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P08LogY ^ 2) 5 q11EdgeS002G032082P08LogP5 q11EdgeS002G032082P08LogP6 q11EdgeS002G032082P08LogP5_exact hBridge19
def q11EdgeS002G032082P08LogPositive : QI := ⟨((39438881521 : Rat) / 137438953472), ((315511052215 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G032082P08LogPositive_exact : logPos q11EdgeS002G032082P08LogArgument q11EdgeS002G032082P08LogK = q11EdgeS002G032082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G032082P08LogArgument q11EdgeS002G032082P08LogK q11EdgeS002G032082P08LogDown q11EdgeS002G032082P08LogUp q11EdgeS002G032082P08LogY q11EdgeS002G032082P08LogH0 q11EdgeS002G032082P08LogP6 q11EdgeS002G032082P08LogPositive
    q11EdgeS002G032082P08LogDown_exact q11EdgeS002G032082P08LogUp_exact q11EdgeS002G032082P08LogY_exact q11EdgeS002G032082P08LogH0_exact q11EdgeS002G032082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P08LogDown = N3.frac (732475457501) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G032082P08LogUp = N3.frac (1464950915003) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G032082P08LogY = N3.frac (182719643613) (1282231271389) := rfl
  have hBridge7 : q11EdgeS002G032082P08LogH0 = N3.frac (4656828591823704429325758686777792158661285894963045796936309549283557585440201074930695785961255632150975866754960440100332) (4625134569202738971119950955260609791790034882686277330607858974630250951949562615203424812429372964741572833422921726481385) := rfl
  have hBridge8 : q11EdgeS002G032082P08LogP6 = N3.frac (1384914218054920586543643595047570094534029359619925238807310100452270304908907084820298633732974834252119513307900428382721606140320881) (19751331238077135266413746542956207319976596315094064912426266764620865478312992583393161866050177857455932259221429554898243265122776547091831921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (732475457501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 732475457500 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G032082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1282231271389 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1282231271388 rfl
  have hInt15 : (0 : Int) * 1282231271389 ≤ (182719643613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182719643613 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G032082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1282231271389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4625134569202738971119950955260609791790034882686277330607858974630250951949562615203424812429372964741572833422921726481385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5930492179014042795040232466587136751158359001767484845248764097235360574298415220294751178108383746348651204023416038081257197991593765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (182719643613 : Int) * (4656828591823704429325758686777792158661285894963045796936309549283557585440201074930695785961255632150975866754960440100332 : Int) * (5930492179014042795040232466587136751158359001767484845248764097235360574298415220294751178108383746348651204023416038081257197991593765 : Int) = (850894060664855919051852173128877078553576109907951479821200048104540301492396338134396242684961557732615334983630146415046297002979516 : Int) * 1282231271389 * 4625134569202738971119950955260609791790034882686277330607858974630250951949562615203424812429372964741572833422921726481385 := rfl
  have hBridge21 : (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogH0) = N3.frac (850894060664855919051852173128877078553576109907951479821200048104540301492396338134396242684961557732615334983630146415046297002979516) (5930492179014042795040232466587136751158359001767484845248764097235360574298415220294751178108383746348651204023416038081257197991593765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5930492179014042795040232466587136751158359001767484845248764097235360574298415220294751178108383746348651204023416038081257197991593765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5930492179014042795040232466587136751158359001767484845248764097235360574298415220294751178108383746348651204023416038081257197991593765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (850894060664855919051852173128877078553576109907951479821200048104540301492396338134396242684961557732615334983630146415046297002979516 : Int) * (5930492179014042795040232466587136751158359001767484845248764097235360574298415220294751178108383746348651204023416038081257197991593765 : Int) = (1701788121329711838103704346257754157107152219815902959642400096209080602984792676268792485369923115465230669967260292830092594005959032 : Int) * 1 * 5930492179014042795040232466587136751158359001767484845248764097235360574298415220294751178108383746348651204023416038081257197991593765 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogH0)) = N3.frac (1701788121329711838103704346257754157107152219815902959642400096209080602984792676268792485369923115465230669967260292830092594005959032) (5930492179014042795040232466587136751158359001767484845248764097235360574298415220294751178108383746348651204023416038081257197991593765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1282231271389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (19751331238077135266413746542956207319976596315094064912426266764620865478312992583393161866050177857455932259221429554898243265122776547091831921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (25325774565024916600304627460281541214443059430827875303788426978318687946814808087081541547154191269835296033781752737451274834360984373159311074600924208269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (182719643613 : Int) * (1384914218054920586543643595047570094534029359619925238807310100452270304908907084820298633732974834252119513307900428382721606140320881 : Int) * (25325774565024916600304627460281541214443059430827875303788426978318687946814808087081541547154191269835296033781752737451274834360984373159311074600924208269 : Int) = (253051032357571659634271481157582099454894563890631352768575618733814060229698346967695728503919981520845022861502577011380921840954383845782183053 : Int) * 1282231271389 * 19751331238077135266413746542956207319976596315094064912426266764620865478312992583393161866050177857455932259221429554898243265122776547091831921 := rfl
  have hBridge31 : (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogP6) = N3.frac (253051032357571659634271481157582099454894563890631352768575618733814060229698346967695728503919981520845022861502577011380921840954383845782183053) (25325774565024916600304627460281541214443059430827875303788426978318687946814808087081541547154191269835296033781752737451274834360984373159311074600924208269) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1282231271389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1282231271389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1644117033327851369989321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (182719643613 : Int) * (182719643613 : Int) * (1644117033327851369989321 : Int) = (33386468162061731693769 : Int) * 1282231271389 * 1282231271389 := rfl
  have hBridge36 : (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogY) = N3.frac (33386468162061731693769) (1644117033327851369989321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G032082P08LogY ^ 2) = (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogY) := pow_two q11EdgeS002G032082P08LogY
  have hBridge38 : (q11EdgeS002G032082P08LogY ^ 2) = N3.frac (33386468162061731693769) (1644117033327851369989321) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1644117033327851369989321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1644117033327851369989321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1644117033327851369989321 - (33386468162061731693769 : Int) * 1) * (1644117033327851369989321 : Int) = (1610730565165789638295552 : Int) * 1 * 1644117033327851369989321 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G032082P08LogY ^ 2)) = N3.frac (1610730565165789638295552) (1644117033327851369989321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (25325774565024916600304627460281541214443059430827875303788426978318687946814808087081541547154191269835296033781752737451274834360984373159311074600924208269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1644117033327851369989321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24811493556401518045357587052040075618588642292949555127459499616224128769946547489009027749221648959221289369114501106890461744310990110846336648631736598528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1610730565165789638295552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (253051032357571659634271481157582099454894563890631352768575618733814060229698346967695728503919981520845022861502577011380921840954383845782183053 : Int) * 1644117033327851369989321 * (24811493556401518045357587052040075618588642292949555127459499616224128769946547489009027749221648959221289369114501106890461744310990110846336648631736598528 : Int) = (253051032357571659634271481157582099454894563890631352768575618733814060229698346967695728503919981520845022861502577011380921840954383845782183053 : Int) * 25325774565024916600304627460281541214443059430827875303788426978318687946814808087081541547154191269835296033781752737451274834360984373159311074600924208269 * (1610730565165789638295552 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogP6) / ((1 : Rat) - (q11EdgeS002G032082P08LogY ^ 2))) = N3.frac (253051032357571659634271481157582099454894563890631352768575618733814060229698346967695728503919981520845022861502577011380921840954383845782183053) (24811493556401518045357587052040075618588642292949555127459499616224128769946547489009027749221648959221289369114501106890461744310990110846336648631736598528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (24811493556401518045357587052040075618588642292949555127459499616224128769946547489009027749221648959221289369114501106890461744310990110846336648631736598528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (12405746778200759022678793526020037809294321146474777563729749808112064384973273744504513874610824479610644684557250553445230872155495055423168324315868299264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (253051032357571659634271481157582099454894563890631352768575618733814060229698346967695728503919981520845022861502577011380921840954383845782183053 : Int) * (12405746778200759022678793526020037809294321146474777563729749808112064384973273744504513874610824479610644684557250553445230872155495055423168324315868299264 : Int) = (253051032357571659634271481157582099454894563890631352768575618733814060229698346967695728503919981520845022861502577011380921840954383845782183053 : Int) * 1 * 24811493556401518045357587052040075618588642292949555127459499616224128769946547489009027749221648959221289369114501106890461744310990110846336648631736598528 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogP6) / ((1 : Rat) - (q11EdgeS002G032082P08LogY ^ 2)))) = N3.frac (253051032357571659634271481157582099454894563890631352768575618733814060229698346967695728503919981520845022861502577011380921840954383845782183053) (12405746778200759022678793526020037809294321146474777563729749808112064384973273744504513874610824479610644684557250553445230872155495055423168324315868299264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS002G032082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS002G032082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS002G032082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G032082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1464950915003 : Int) * 549755813888 - (732475457501 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G032082P08LogUp - q11EdgeS002G032082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1464950915002 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (732475457501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1464950915002 : Int) = (1 : Int) * 1099511627776 * (732475457501 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G032082P08LogUp - q11EdgeS002G032082P08LogDown) / q11EdgeS002G032082P08LogDown) = N3.frac (1) (1464950915002) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5930492179014042795040232466587136751158359001767484845248764097235360574298415220294751178108383746348651204023416038081257197991593765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (12405746778200759022678793526020037809294321146474777563729749808112064384973273744504513874610824479610644684557250553445230872155495055423168324315868299264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4776212509607292223731335507517714556578313641392789362035953676123144788214710391634237841725167424650098203554541463076413885779865596337919804861609295216640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1701788121329711838103704346257754157107152219815902959642400096209080602984792676268792485369923115465230669967260292830092594005959032 : Int) * 12405746778200759022678793526020037809294321146474777563729749808112064384973273744504513874610824479610644684557250553445230872155495055423168324315868299264 - (253051032357571659634271481157582099454894563890631352768575618733814060229698346967695728503919981520845022861502577011380921840954383845782183053 : Int) * 5930492179014042795040232466587136751158359001767484845248764097235360574298415220294751178108383746348651204023416038081257197991593765) * (4776212509607292223731335507517714556578313641392789362035953676123144788214710391634237841725167424650098203554541463076413885779865596337919804861609295216640 : Int) = (1370561071133492421225778969720542845908644793664883203174848597242187702140549123096941586169770262367523427578753673175636459708504727947963324270253669437427 : Int) * 5930492179014042795040232466587136751158359001767484845248764097235360574298415220294751178108383746348651204023416038081257197991593765 * 12405746778200759022678793526020037809294321146474777563729749808112064384973273744504513874610824479610644684557250553445230872155495055423168324315868299264 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogP6) / ((1 : Rat) - (q11EdgeS002G032082P08LogY ^ 2))))) = N3.frac (1370561071133492421225778969720542845908644793664883203174848597242187702140549123096941586169770262367523427578753673175636459708504727947963324270253669437427) (4776212509607292223731335507517714556578313641392789362035953676123144788214710391634237841725167424650098203554541463076413885779865596337919804861609295216640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G032082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (4776212509607292223731335507517714556578313641392789362035953676123144788214710391634237841725167424650098203554541463076413885779865596337919804861609295216640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4776212509607292223731335507517714556578313641392789362035953676123144788214710391634237841725167424650098203554541463076413885779865596337919804861609295216640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1370561071133492421225778969720542845908644793664883203174848597242187702140549123096941586169770262367523427578753673175636459708504727947963324270253669437427 : Int) * 1 + (0 : Int) * 4776212509607292223731335507517714556578313641392789362035953676123144788214710391634237841725167424650098203554541463076413885779865596337919804861609295216640) * (4776212509607292223731335507517714556578313641392789362035953676123144788214710391634237841725167424650098203554541463076413885779865596337919804861609295216640 : Int) = (1370561071133492421225778969720542845908644793664883203174848597242187702140549123096941586169770262367523427578753673175636459708504727947963324270253669437427 : Int) * 4776212509607292223731335507517714556578313641392789362035953676123144788214710391634237841725167424650098203554541463076413885779865596337919804861609295216640 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogP6) / ((1 : Rat) - (q11EdgeS002G032082P08LogY ^ 2))))) + ((q11EdgeS002G032082P08LogK : Rat) * L2.lo)) = N3.frac (1370561071133492421225778969720542845908644793664883203174848597242187702140549123096941586169770262367523427578753673175636459708504727947963324270253669437427) (4776212509607292223731335507517714556578313641392789362035953676123144788214710391634237841725167424650098203554541463076413885779865596337919804861609295216640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5930492179014042795040232466587136751158359001767484845248764097235360574298415220294751178108383746348651204023416038081257197991593765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (12405746778200759022678793526020037809294321146474777563729749808112064384973273744504513874610824479610644684557250553445230872155495055423168324315868299264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4776212509607292223731335507517714556578313641392789362035953676123144788214710391634237841725167424650098203554541463076413885779865596337919804861609295216640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1701788121329711838103704346257754157107152219815902959642400096209080602984792676268792485369923115465230669967260292830092594005959032 : Int) * 12405746778200759022678793526020037809294321146474777563729749808112064384973273744504513874610824479610644684557250553445230872155495055423168324315868299264 + (253051032357571659634271481157582099454894563890631352768575618733814060229698346967695728503919981520845022861502577011380921840954383845782183053 : Int) * 5930492179014042795040232466587136751158359001767484845248764097235360574298415220294751178108383746348651204023416038081257197991593765) * (4776212509607292223731335507517714556578313641392789362035953676123144788214710391634237841725167424650098203554541463076413885779865596337919804861609295216640 : Int) = (1370561071328341716141109147638931886399983010245152017370634738873990928565585949473809313334895973315541813349804340778993444007268037765498199831505950388237 : Int) * 5930492179014042795040232466587136751158359001767484845248764097235360574298415220294751178108383746348651204023416038081257197991593765 * 12405746778200759022678793526020037809294321146474777563729749808112064384973273744504513874610824479610644684557250553445230872155495055423168324315868299264 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogP6) / ((1 : Rat) - (q11EdgeS002G032082P08LogY ^ 2))))) = N3.frac (1370561071328341716141109147638931886399983010245152017370634738873990928565585949473809313334895973315541813349804340778993444007268037765498199831505950388237) (4776212509607292223731335507517714556578313641392789362035953676123144788214710391634237841725167424650098203554541463076413885779865596337919804861609295216640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (4776212509607292223731335507517714556578313641392789362035953676123144788214710391634237841725167424650098203554541463076413885779865596337919804861609295216640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1464950915002 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4776212509607292223731335507517714556578313641392789362035953676123144788214710391634237841725167424650098203554541463076413885779865596337919804861609295216640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1370561071328341716141109147638931886399983010245152017370634738873990928565585949473809313334895973315541813349804340778993444007268037765498199831505950388237 : Int) * 1464950915002 + (1 : Int) * 4776212509607292223731335507517714556578313641392789362035953676123144788214710391634237841725167424650098203554541463076413885779865596337919804861609295216640) * (4776212509607292223731335507517714556578313641392789362035953676123144788214710391634237841725167424650098203554541463076413885779865596337919804861609295216640 : Int) = (1370561071331602038695739431329100491769356343375456637150425913735625368601687688697025885688917681064717234704554474069872368231493431718258326820765791596557 : Int) * 4776212509607292223731335507517714556578313641392789362035953676123144788214710391634237841725167424650098203554541463076413885779865596337919804861609295216640 * 1464950915002 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogP6) / ((1 : Rat) - (q11EdgeS002G032082P08LogY ^ 2))))) + ((q11EdgeS002G032082P08LogUp - q11EdgeS002G032082P08LogDown) / q11EdgeS002G032082P08LogDown)) = N3.frac (1370561071331602038695739431329100491769356343375456637150425913735625368601687688697025885688917681064717234704554474069872368231493431718258326820765791596557) (4776212509607292223731335507517714556578313641392789362035953676123144788214710391634237841725167424650098203554541463076413885779865596337919804861609295216640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G032082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4776212509607292223731335507517714556578313641392789362035953676123144788214710391634237841725167424650098203554541463076413885779865596337919804861609295216640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4776212509607292223731335507517714556578313641392789362035953676123144788214710391634237841725167424650098203554541463076413885779865596337919804861609295216640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1370561071331602038695739431329100491769356343375456637150425913735625368601687688697025885688917681064717234704554474069872368231493431718258326820765791596557 : Int) * 1 + (0 : Int) * 4776212509607292223731335507517714556578313641392789362035953676123144788214710391634237841725167424650098203554541463076413885779865596337919804861609295216640) * (4776212509607292223731335507517714556578313641392789362035953676123144788214710391634237841725167424650098203554541463076413885779865596337919804861609295216640 : Int) = (1370561071331602038695739431329100491769356343375456637150425913735625368601687688697025885688917681064717234704554474069872368231493431718258326820765791596557 : Int) * 4776212509607292223731335507517714556578313641392789362035953676123144788214710391634237841725167424650098203554541463076413885779865596337919804861609295216640 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogP6) / ((1 : Rat) - (q11EdgeS002G032082P08LogY ^ 2))))) + ((q11EdgeS002G032082P08LogUp - q11EdgeS002G032082P08LogDown) / q11EdgeS002G032082P08LogDown)) + ((q11EdgeS002G032082P08LogK : Rat) * L2.hi)) = N3.frac (1370561071331602038695739431329100491769356343375456637150425913735625368601687688697025885688917681064717234704554474069872368231493431718258326820765791596557) (4776212509607292223731335507517714556578313641392789362035953676123144788214710391634237841725167424650098203554541463076413885779865596337919804861609295216640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4776212509607292223731335507517714556578313641392789362035953676123144788214710391634237841725167424650098203554541463076413885779865596337919804861609295216640 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (315511052168 : Int) * 4776212509607292223731335507517714556578313641392789362035953676123144788214710391634237841725167424650098203554541463076413885779865596337919804861609295216640 ≤ (1370561071133492421225778969720542845908644793664883203174848597242187702140549123096941586169770262367523427578753673175636459708504727947963324270253669437427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4243799458797563282289886686652275985716974787337493297187113613255403910885915201242443822362935966910287036661683672261104366855349584043149056051367045496832 rfl
  have hInt114 : (1370561071133492421225778969720542845908644793664883203174848597242187702140549123096941586169770262367523427578753673175636459708504727947963324270253669437427 : Int) * 1099511627776 < ((315511052168 : Int)+1) * 4776212509607292223731335507517714556578313641392789362035953676123144788214710391634237841725167424650098203554541463076413885779865596337919804861609295216640 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 532413050809728941441448820865438570861338854055296064848840062867740877328795190391794019362231457739811166892857790815309518924516012294770748810242249719807 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogP6) / ((1 : Rat) - (q11EdgeS002G032082P08LogY ^ 2))))) + ((q11EdgeS002G032082P08LogK : Rat) * L2.lo))) = N3.frac (315511052168) 1099511627776 := root129_rdn_cert (315511052168 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4776212509607292223731335507517714556578313641392789362035953676123144788214710391634237841725167424650098203554541463076413885779865596337919804861609295216640 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((315511052215 : Int)-1) * 4776212509607292223731335507517714556578313641392789362035953676123144788214710391634237841725167424650098203554541463076413885779865596337919804861609295216640 < (1370561071331602038695739431329100491769356343375456637150425913735625368601687688697025885688917681064717234704554474069872368231493431718258326820765791596557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2361851999339034916234025872678910970990685352138260930574825584268169362247683593186015514465414549241596271898576566607607219918858802530493130022525465526271 rfl
  have hInt118 : (1370561071331602038695739431329100491769356343375456637150425913735625368601687688697025885688917681064717234704554474069872368231493431718258326820765791596557 : Int) * 1099511627776 ≤ (315511052215 : Int) * 4776212509607292223731335507517714556578313641392789362035953676123144788214710391634237841725167424650098203554541463076413885779865596337919804861609295216640 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2414360510268257307497309634838803585587628289254528431461128091854975425967026798448222327259752875408501931655964896468806665861006793807426674839083829690368 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogP6) / ((1 : Rat) - (q11EdgeS002G032082P08LogY ^ 2))))) + ((q11EdgeS002G032082P08LogUp - q11EdgeS002G032082P08LogDown) / q11EdgeS002G032082P08LogDown)) + ((q11EdgeS002G032082P08LogK : Rat) * L2.hi))) = N3.frac (315511052215) 1099511627776 := root129_rup_cert (315511052215 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G032082P08LogPositive.lo = N3.frac (39438881521) (137438953472) := rfl
  have hBridge121 : q11EdgeS002G032082P08LogPositive.hi = N3.frac (315511052215) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (315511052168 : Int) * 137438953472 = (39438881521 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogP6) / ((1 : Rat) - (q11EdgeS002G032082P08LogY ^ 2))))) + ((q11EdgeS002G032082P08LogK : Rat) * L2.lo))) = q11EdgeS002G032082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (315511052215 : Int) * 1099511627776 = (315511052215 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G032082P08LogY * q11EdgeS002G032082P08LogP6) / ((1 : Rat) - (q11EdgeS002G032082P08LogY ^ 2))))) + ((q11EdgeS002G032082P08LogUp - q11EdgeS002G032082P08LogDown) / q11EdgeS002G032082P08LogDown)) + ((q11EdgeS002G032082P08LogK : Rat) * L2.hi))) = q11EdgeS002G032082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G032082P08LogValue : QI := ⟨((39438881521 : Rat) / 137438953472), ((315511052215 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G032082P08LogValue_exact : logI q11EdgeS002G032082P08LogArgument = q11EdgeS002G032082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G032082P08LogArgument q11EdgeS002G032082P08LogK q11EdgeS002G032082P08LogPositive q11EdgeS002G032082P08LogValue q11EdgeS002G032082P08LogK_exact q11EdgeS002G032082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P08LogArgument = N3.frac (33809460574329453283840906890903750980423681) (25375522585510466609490674353897242025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25375522585510466609490674353897242025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25375522585510466609490674353897242024999999 rfl
  have hInt7 : (0 : Int) * 25375522585510466609490674353897242025000000 < (33809460574329453283840906890903750980423681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33809460574329453283840906890903750980423680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G032082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G032082P08LogPositive.lo = N3.frac (39438881521) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G032082P08LogPositive.hi = N3.frac (315511052215) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G032082P08LogValue.lo = N3.frac (39438881521) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G032082P08LogValue.hi = N3.frac (315511052215) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (39438881521 : Int) * 137438953472 = (39438881521 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G032082P08LogPositive.lo = q11EdgeS002G032082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (315511052215 : Int) * 1099511627776 = (315511052215 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G032082P08LogPositive.hi = q11EdgeS002G032082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G032082P08AtanMagnitude : Rat := ((5729615310698749089791 : Rat) / 990438774350000000000)
def q11EdgeS002G032082P08AtanReduced : Rat := ((990438774350000000000 : Rat) / 5729615310698749089791)
def q11EdgeS002G032082P08AtanRatio : Rat := ((-1767860213298749089791 : Rat) / 23908900017144996359164)
def q11EdgeS002G032082P08AtanDown : Rat := ((-40649776013 : Rat) / 549755813888)
def q11EdgeS002G032082P08AtanUp : Rat := ((-81299552025 : Rat) / 1099511627776)
def q11EdgeS002G032082P08AtanIndex : Nat := 1
theorem q11EdgeS002G032082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G032082P08AtanArgument = q11EdgeS002G032082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G032082P08AtanArgument = N3.frac (5729615310698749089791) (990438774350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt5 : (0 : Int) * 990438774350000000000 ≤ (5729615310698749089791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5729615310698749089791 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G032082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G032082P08AtanMagnitude = N3.frac (5729615310698749089791) (990438774350000000000) := rfl
  have hInt8 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5729615310698749089791 : Int) * 990438774350000000000 = (5729615310698749089791 : Int) * 990438774350000000000 := rfl
  have hBridge11 : q11EdgeS002G032082P08AtanArgument = q11EdgeS002G032082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G032082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G032082P08AtanMagnitude = q11EdgeS002G032082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G032082P08AtanMagnitude = N3.frac (5729615310698749089791) (990438774350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt5 : (1 : Int) * 990438774350000000000 < (5729615310698749089791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4739176536348749089790 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G032082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5729615310698749089791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5729615310698749089791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 990438774350000000000 * (5729615310698749089791 : Int) = (990438774350000000000 : Int) * 1 * (5729615310698749089791 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G032082P08AtanMagnitude) = N3.frac (990438774350000000000) (5729615310698749089791) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G032082P08AtanReduced = N3.frac (990438774350000000000) (5729615310698749089791) := rfl
  have hInt14 : (5729615310698749089791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5729615310698749089791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (990438774350000000000 : Int) * 5729615310698749089791 = (990438774350000000000 : Int) * 5729615310698749089791 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G032082P08AtanMagnitude) = q11EdgeS002G032082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G032082P08AtanIndex_exact : atIdx q11EdgeS002G032082P08AtanReduced = q11EdgeS002G032082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G032082P08AtanReduced = N3.frac (990438774350000000000) (5729615310698749089791) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5729615310698749089791 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5729615310698749089790 rfl
  have hInt12 : (1 : Int) * 5729615310698749089791 ≤ (990438774350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2193894884101250910209 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G032082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5729615310698749089791 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5729615310698749089790 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (990438774350000000000 : Int) * 8 < (3 : Int) * 5729615310698749089791 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9265335737296247269372 rfl
  have hBridge25 : q11EdgeS002G032082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G032082P08AtanIndex]
theorem q11EdgeS002G032082P08AtanRatio_exact : (q11EdgeS002G032082P08AtanReduced - (q11EdgeS002G032082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G032082P08AtanReduced * ((q11EdgeS002G032082P08AtanIndex : Rat) / 4)) = q11EdgeS002G032082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G032082P08AtanReduced = N3.frac (990438774350000000000) (5729615310698749089791) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G032082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G032082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G032082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G032082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5729615310698749089791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22918461242794996359164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((990438774350000000000 : Int) * 4 - (1 : Int) * 5729615310698749089791) * (22918461242794996359164 : Int) = (-1767860213298749089791 : Int) * 5729615310698749089791 * 4 := rfl
  have hBridge16 : (q11EdgeS002G032082P08AtanReduced - ((q11EdgeS002G032082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1767860213298749089791) (22918461242794996359164) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5729615310698749089791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5729615310698749089791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (990438774350000000000 : Int) * (1 : Int) * (5729615310698749089791 : Int) = (247609693587500000000 : Int) * 5729615310698749089791 * 4 := rfl
  have hBridge22 : (q11EdgeS002G032082P08AtanReduced * ((q11EdgeS002G032082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (247609693587500000000) (5729615310698749089791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5729615310698749089791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5729615310698749089791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5729615310698749089791 + (247609693587500000000 : Int) * 1) * (5729615310698749089791 : Int) = (5977225004286249089791 : Int) * 1 * 5729615310698749089791 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G032082P08AtanReduced * ((q11EdgeS002G032082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5977225004286249089791) (5729615310698749089791) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (22918461242794996359164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5729615310698749089791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23908900017144996359164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5977225004286249089791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1767860213298749089791 : Int) * 5729615310698749089791 * (23908900017144996359164 : Int) = (-1767860213298749089791 : Int) * 22918461242794996359164 * (5977225004286249089791 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G032082P08AtanReduced - ((q11EdgeS002G032082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G032082P08AtanReduced * ((q11EdgeS002G032082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1767860213298749089791) (23908900017144996359164) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G032082P08AtanRatio = N3.frac (-1767860213298749089791) (23908900017144996359164) := rfl
  have hInt35 : (23908900017144996359164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (23908900017144996359164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1767860213298749089791 : Int) * 23908900017144996359164 = (-1767860213298749089791 : Int) * 23908900017144996359164 := rfl
  have hBridge38 : ((q11EdgeS002G032082P08AtanReduced - ((q11EdgeS002G032082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G032082P08AtanReduced * ((q11EdgeS002G032082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G032082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G032082P08AtanDown_exact : rdn q11EdgeS002G032082P08AtanRatio = q11EdgeS002G032082P08AtanDown := by
  have hBridge1 : q11EdgeS002G032082P08AtanRatio = N3.frac (-1767860213298749089791) (23908900017144996359164) := rfl
  have hInt2 : 0 < (23908900017144996359164 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-81299552026 : Int) * 23908900017144996359164 ≤ (-1767860213298749089791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23777749186733406231448 rfl
  have hInt4 : (-1767860213298749089791 : Int) * 1099511627776 < ((-81299552026 : Int)+1) * 23908900017144996359164 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131150830411590127715 rfl
  have hBridge5 : (rdn q11EdgeS002G032082P08AtanRatio) = N3.frac (-81299552026) 1099511627776 := root129_rdn_cert (-81299552026 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G032082P08AtanDown = N3.frac (-40649776013) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-81299552026 : Int) * 549755813888 = (-40649776013 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G032082P08AtanRatio) = q11EdgeS002G032082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G032082P08AtanUp_exact : rup q11EdgeS002G032082P08AtanRatio = q11EdgeS002G032082P08AtanUp := by
  have hBridge1 : q11EdgeS002G032082P08AtanRatio = N3.frac (-1767860213298749089791) (23908900017144996359164) := rfl
  have hInt2 : 0 < (23908900017144996359164 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-81299552025 : Int)-1) * 23908900017144996359164 < (-1767860213298749089791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23777749186733406231447 rfl
  have hInt4 : (-1767860213298749089791 : Int) * 1099511627776 ≤ (-81299552025 : Int) * 23908900017144996359164 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131150830411590127716 rfl
  have hBridge5 : (rup q11EdgeS002G032082P08AtanRatio) = N3.frac (-81299552025) 1099511627776 := root129_rup_cert (-81299552025 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G032082P08AtanUp = N3.frac (-81299552025) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-81299552025 : Int) * 1099511627776 = (-81299552025 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G032082P08AtanRatio) = q11EdgeS002G032082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G032082P08AtanH0 : Rat := ((113271646151180891073058199184498267370216264624312901453901885405912313339750073321747573953465372501719707387544417761 : Rat) / (45 * 2 ^ 390))
def q11EdgeS002G032082P08AtanH1 : Rat := ((124746525831642406940555766505372028224375929044332948696959879852818951953877238202597940233351 : Rat) / (45 * 2 ^ 312))
def q11EdgeS002G032082P08AtanH2 : Rat := ((247496667036260249266222808192748170128773542123876405560684575239033681 : Rat) / (45 * 2 ^ 234))
def q11EdgeS002G032082P08AtanH3 : Rat := ((818614449104425655140697668346834428208145727085 : Rat) / (63 * 2 ^ 156))
def q11EdgeS002G032082P08AtanH4 : Rat := ((300879487757369690805133 : Rat) / (9 * 2 ^ 78))
def q11EdgeS002G032082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G032082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G032082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G032082P08AtanP1 : Rat := ((1652404289907070176169 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G032082P08AtanP2 : Rat := ((2730439937303288820874058682177260695516561 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G032082P08AtanP3 : Rat := ((4511790665733546176366614800800714124947260306498175454727034809 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G032082P08AtanP4 : Rat := ((7455302251220787787012322255063942286018201432833957776114678587840218949006625266721 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G032082P08AtanP5 : Rat := ((12319173422471067551625962063398041000739590261418955813318022955309490005056659423444520974601784082971849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G032082P08AtanP6 : Rat := ((20356255011400355807292762544669073775060522917381659009546353465856262365253620832116282376032903694984471016623336185497666481 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G032082P08AtanH6_exact : hsum (-q11EdgeS002G032082P08AtanDown ^ 2) 6 0 = q11EdgeS002G032082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G032082P08AtanDown = N3.frac (-40649776013) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-40649776013 : Int) * (-40649776013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1652404289907070176169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G032082P08AtanDown * q11EdgeS002G032082P08AtanDown) = N3.frac (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P08AtanDown ^ 2) = (q11EdgeS002G032082P08AtanDown * q11EdgeS002G032082P08AtanDown) := pow_two q11EdgeS002G032082P08AtanDown
  have hBridge8 : (q11EdgeS002G032082P08AtanDown ^ 2) = N3.frac (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P08AtanDown ^ 2)) = N3.frac (-1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G032082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G032082P08AtanH5_exact : hsum (-q11EdgeS002G032082P08AtanDown ^ 2) 5 1 = q11EdgeS002G032082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G032082P08AtanDown = N3.frac (-40649776013) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-40649776013 : Int) * (-40649776013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1652404289907070176169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G032082P08AtanDown * q11EdgeS002G032082P08AtanDown) = N3.frac (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P08AtanDown ^ 2) = (q11EdgeS002G032082P08AtanDown * q11EdgeS002G032082P08AtanDown) := pow_two q11EdgeS002G032082P08AtanDown
  have hBridge8 : (q11EdgeS002G032082P08AtanDown ^ 2) = N3.frac (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P08AtanDown ^ 2)) = N3.frac (-1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1652404289907070176169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P08AtanDown ^ 2)) * q11EdgeS002G032082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G032082P08AtanDown ^ 2)) * q11EdgeS002G032082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G032082P08AtanDown ^ 2)) * q11EdgeS002G032082P08AtanH6)) = q11EdgeS002G032082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P08AtanDown ^ 2) 5 0 q11EdgeS002G032082P08AtanH6 q11EdgeS002G032082P08AtanH5 q11EdgeS002G032082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a393359c7d840d17 : q11EdgeS002G032082P08AtanH4 = N3.frac (300879487757369690805133) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G032082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P08AtanH4_exact : hsum (-q11EdgeS002G032082P08AtanDown ^ 2) 4 2 = q11EdgeS002G032082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G032082P08AtanDown = N3.frac (-40649776013) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-40649776013 : Int) * (-40649776013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1652404289907070176169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G032082P08AtanDown * q11EdgeS002G032082P08AtanDown) = N3.frac (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P08AtanDown ^ 2) = (q11EdgeS002G032082P08AtanDown * q11EdgeS002G032082P08AtanDown) := pow_two q11EdgeS002G032082P08AtanDown
  have hBridge8 : (q11EdgeS002G032082P08AtanDown ^ 2) = N3.frac (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P08AtanDown ^ 2)) = N3.frac (-1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P08AtanH4 = N3.frac (300879487757369690805133) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a393359c7d840d17
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1652404289907070176169 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-150218571809733652379 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P08AtanDown ^ 2)) * q11EdgeS002G032082P08AtanH5) = N3.frac (-150218571809733652379) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-150218571809733652379 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (300879487757369690805133 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G032082P08AtanDown ^ 2)) * q11EdgeS002G032082P08AtanH5)) = N3.frac (300879487757369690805133) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (300879487757369690805133 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (300879487757369690805133 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G032082P08AtanDown ^ 2)) * q11EdgeS002G032082P08AtanH5)) = q11EdgeS002G032082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P08AtanDown ^ 2) 4 1 q11EdgeS002G032082P08AtanH5 q11EdgeS002G032082P08AtanH4 q11EdgeS002G032082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_34821f10615bc045 : q11EdgeS002G032082P08AtanH3 = N3.frac (818614449104425655140697668346834428208145727085) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G032082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P08AtanH3_exact : hsum (-q11EdgeS002G032082P08AtanDown ^ 2) 3 3 = q11EdgeS002G032082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G032082P08AtanDown = N3.frac (-40649776013) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-40649776013 : Int) * (-40649776013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1652404289907070176169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G032082P08AtanDown * q11EdgeS002G032082P08AtanDown) = N3.frac (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P08AtanDown ^ 2) = (q11EdgeS002G032082P08AtanDown * q11EdgeS002G032082P08AtanDown) := pow_two q11EdgeS002G032082P08AtanDown
  have hBridge8 : (q11EdgeS002G032082P08AtanDown ^ 2) = N3.frac (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P08AtanDown ^ 2)) = N3.frac (-1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P08AtanH3 = N3.frac (818614449104425655140697668346834428208145727085) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_34821f10615bc045
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P08AtanH4 = N3.frac (300879487757369690805133) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a393359c7d840d17
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1652404289907070176169 : Int) * (300879487757369690805133 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-497174556315319478410721436582110049759475477 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P08AtanDown ^ 2)) * q11EdgeS002G032082P08AtanH4) = N3.frac (-497174556315319478410721436582110049759475477) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-497174556315319478410721436582110049759475477 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (818614449104425655140697668346834428208145727085 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G032082P08AtanDown ^ 2)) * q11EdgeS002G032082P08AtanH4)) = N3.frac (818614449104425655140697668346834428208145727085) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (818614449104425655140697668346834428208145727085 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (818614449104425655140697668346834428208145727085 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G032082P08AtanDown ^ 2)) * q11EdgeS002G032082P08AtanH4)) = q11EdgeS002G032082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P08AtanDown ^ 2) 3 2 q11EdgeS002G032082P08AtanH4 q11EdgeS002G032082P08AtanH3 q11EdgeS002G032082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fd7444f66a4d31f0 : q11EdgeS002G032082P08AtanH2 = N3.frac (247496667036260249266222808192748170128773542123876405560684575239033681) (((45 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G032082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P08AtanH2_exact : hsum (-q11EdgeS002G032082P08AtanDown ^ 2) 2 4 = q11EdgeS002G032082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G032082P08AtanDown = N3.frac (-40649776013) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-40649776013 : Int) * (-40649776013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1652404289907070176169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G032082P08AtanDown * q11EdgeS002G032082P08AtanDown) = N3.frac (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P08AtanDown ^ 2) = (q11EdgeS002G032082P08AtanDown * q11EdgeS002G032082P08AtanDown) := pow_two q11EdgeS002G032082P08AtanDown
  have hBridge8 : (q11EdgeS002G032082P08AtanDown ^ 2) = N3.frac (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P08AtanDown ^ 2)) = N3.frac (-1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P08AtanH2 = N3.frac (247496667036260249266222808192748170128773542123876405560684575239033681) (((45 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fd7444f66a4d31f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P08AtanH3 = N3.frac (818614449104425655140697668346834428208145727085) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_34821f10615bc045
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1652404289907070176169 : Int) * (818614449104425655140697668346834428208145727085 : Int) * (((9 * 2 ^ 234 : Nat) : Int) : Int) = (-193240289640009416285680569844949231893276174851502085033259363548195 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P08AtanDown ^ 2)) * q11EdgeS002G032082P08AtanH3) = N3.frac (-193240289640009416285680569844949231893276174851502085033259363548195) (((9 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 234 : Nat) : Int) + (-193240289640009416285680569844949231893276174851502085033259363548195 : Int) * 5) * (((45 * 2 ^ 234 : Nat) : Int) : Int) = (247496667036260249266222808192748170128773542123876405560684575239033681 : Int) * 5 * ((9 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G032082P08AtanDown ^ 2)) * q11EdgeS002G032082P08AtanH3)) = N3.frac (247496667036260249266222808192748170128773542123876405560684575239033681) (((45 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (247496667036260249266222808192748170128773542123876405560684575239033681 : Int) * ((45 * 2 ^ 234 : Nat) : Int) = (247496667036260249266222808192748170128773542123876405560684575239033681 : Int) * ((45 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G032082P08AtanDown ^ 2)) * q11EdgeS002G032082P08AtanH3)) = q11EdgeS002G032082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P08AtanDown ^ 2) 2 3 q11EdgeS002G032082P08AtanH3 q11EdgeS002G032082P08AtanH2 q11EdgeS002G032082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7ff50da48d963f85 : q11EdgeS002G032082P08AtanH1 = N3.frac (124746525831642406940555766505372028224375929044332948696959879852818951953877238202597940233351) (((45 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G032082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P08AtanH1_exact : hsum (-q11EdgeS002G032082P08AtanDown ^ 2) 1 5 = q11EdgeS002G032082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G032082P08AtanDown = N3.frac (-40649776013) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-40649776013 : Int) * (-40649776013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1652404289907070176169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G032082P08AtanDown * q11EdgeS002G032082P08AtanDown) = N3.frac (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P08AtanDown ^ 2) = (q11EdgeS002G032082P08AtanDown * q11EdgeS002G032082P08AtanDown) := pow_two q11EdgeS002G032082P08AtanDown
  have hBridge8 : (q11EdgeS002G032082P08AtanDown ^ 2) = N3.frac (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P08AtanDown ^ 2)) = N3.frac (-1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P08AtanH1 = N3.frac (124746525831642406940555766505372028224375929044332948696959879852818951953877238202597940233351) (((45 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7ff50da48d963f85
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P08AtanH2 = N3.frac (247496667036260249266222808192748170128773542123876405560684575239033681) (((45 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fd7444f66a4d31f0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-1652404289907070176169 : Int) * (247496667036260249266222808192748170128773542123876405560684575239033681 : Int) * (((45 * 2 ^ 312 : Nat) : Int) : Int) = (-408964554348418199777536590500165990626289062502174542124589355514235103582169025309994548089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((45 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P08AtanDown ^ 2)) * q11EdgeS002G032082P08AtanH2) = N3.frac (-408964554348418199777536590500165990626289062502174542124589355514235103582169025309994548089) (((45 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 312 : Nat) : Int) + (-408964554348418199777536590500165990626289062502174542124589355514235103582169025309994548089 : Int) * 3) * (((45 * 2 ^ 312 : Nat) : Int) : Int) = (124746525831642406940555766505372028224375929044332948696959879852818951953877238202597940233351 : Int) * 3 * ((45 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G032082P08AtanDown ^ 2)) * q11EdgeS002G032082P08AtanH2)) = N3.frac (124746525831642406940555766505372028224375929044332948696959879852818951953877238202597940233351) (((45 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (124746525831642406940555766505372028224375929044332948696959879852818951953877238202597940233351 : Int) * ((45 * 2 ^ 312 : Nat) : Int) = (124746525831642406940555766505372028224375929044332948696959879852818951953877238202597940233351 : Int) * ((45 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G032082P08AtanDown ^ 2)) * q11EdgeS002G032082P08AtanH2)) = q11EdgeS002G032082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P08AtanDown ^ 2) 1 4 q11EdgeS002G032082P08AtanH2 q11EdgeS002G032082P08AtanH1 q11EdgeS002G032082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_752ca02940ff80b4 : q11EdgeS002G032082P08AtanH0 = N3.frac (113271646151180891073058199184498267370216264624312901453901885405912313339750073321747573953465372501719707387544417761) (((45 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G032082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P08AtanH0_exact : hsum (-q11EdgeS002G032082P08AtanDown ^ 2) 0 6 = q11EdgeS002G032082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G032082P08AtanDown = N3.frac (-40649776013) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-40649776013 : Int) * (-40649776013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1652404289907070176169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G032082P08AtanDown * q11EdgeS002G032082P08AtanDown) = N3.frac (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P08AtanDown ^ 2) = (q11EdgeS002G032082P08AtanDown * q11EdgeS002G032082P08AtanDown) := pow_two q11EdgeS002G032082P08AtanDown
  have hBridge8 : (q11EdgeS002G032082P08AtanDown ^ 2) = N3.frac (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P08AtanDown ^ 2)) = N3.frac (-1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P08AtanH0 = N3.frac (113271646151180891073058199184498267370216264624312901453901885405912313339750073321747573953465372501719707387544417761) (((45 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_752ca02940ff80b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P08AtanH1 = N3.frac (124746525831642406940555766505372028224375929044332948696959879852818951953877238202597940233351) (((45 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7ff50da48d963f85
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-1652404289907070176169 : Int) * (124746525831642406940555766505372028224375929044332948696959879852818951953877238202597940233351 : Int) * (((45 * 2 ^ 390 : Nat) : Int) : Int) = (-206131694435209058305436303915340388413384474627584949789199598315365362161893239125512860603184543803381224539212319 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((45 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P08AtanDown ^ 2)) * q11EdgeS002G032082P08AtanH1) = N3.frac (-206131694435209058305436303915340388413384474627584949789199598315365362161893239125512860603184543803381224539212319) (((45 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 390 : Nat) : Int) + (-206131694435209058305436303915340388413384474627584949789199598315365362161893239125512860603184543803381224539212319 : Int) * 1) * (((45 * 2 ^ 390 : Nat) : Int) : Int) = (113271646151180891073058199184498267370216264624312901453901885405912313339750073321747573953465372501719707387544417761 : Int) * 1 * ((45 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G032082P08AtanDown ^ 2)) * q11EdgeS002G032082P08AtanH1)) = N3.frac (113271646151180891073058199184498267370216264624312901453901885405912313339750073321747573953465372501719707387544417761) (((45 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (113271646151180891073058199184498267370216264624312901453901885405912313339750073321747573953465372501719707387544417761 : Int) * ((45 * 2 ^ 390 : Nat) : Int) = (113271646151180891073058199184498267370216264624312901453901885405912313339750073321747573953465372501719707387544417761 : Int) * ((45 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G032082P08AtanDown ^ 2)) * q11EdgeS002G032082P08AtanH1)) = q11EdgeS002G032082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P08AtanDown ^ 2) 0 5 q11EdgeS002G032082P08AtanH1 q11EdgeS002G032082P08AtanH0 q11EdgeS002G032082P08AtanH1_exact hBridge33
theorem q11EdgeS002G032082P08AtanP0_exact : (q11EdgeS002G032082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G032082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G032082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G032082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e56b8d3150fbe969 : q11EdgeS002G032082P08AtanP1 = N3.frac (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G032082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P08AtanP1_exact : (q11EdgeS002G032082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G032082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G032082P08AtanP1 = N3.frac (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e56b8d3150fbe969
  have hBridge2 : q11EdgeS002G032082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G032082P08AtanDown = N3.frac (-40649776013) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-40649776013 : Int) * (-40649776013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1652404289907070176169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G032082P08AtanDown * q11EdgeS002G032082P08AtanDown) = N3.frac (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P08AtanDown ^ 2) = (q11EdgeS002G032082P08AtanDown * q11EdgeS002G032082P08AtanDown) := pow_two q11EdgeS002G032082P08AtanDown
  have hBridge10 : (q11EdgeS002G032082P08AtanDown ^ 2) = N3.frac (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1652404289907070176169 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1652404289907070176169 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P08AtanP0 * (q11EdgeS002G032082P08AtanDown ^ 2)) = N3.frac (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1652404289907070176169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1652404289907070176169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P08AtanP0 * (q11EdgeS002G032082P08AtanDown ^ 2)) = q11EdgeS002G032082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P08AtanDown ^ 2) 0 q11EdgeS002G032082P08AtanP0 q11EdgeS002G032082P08AtanP1 q11EdgeS002G032082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_310e90980ffa177e : q11EdgeS002G032082P08AtanP2 = N3.frac (2730439937303288820874058682177260695516561) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G032082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P08AtanP2_exact : (q11EdgeS002G032082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G032082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G032082P08AtanP2 = N3.frac (2730439937303288820874058682177260695516561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_310e90980ffa177e
  have hBridge2 : q11EdgeS002G032082P08AtanP1 = N3.frac (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e56b8d3150fbe969
  have hBridge3 : q11EdgeS002G032082P08AtanDown = N3.frac (-40649776013) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-40649776013 : Int) * (-40649776013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1652404289907070176169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G032082P08AtanDown * q11EdgeS002G032082P08AtanDown) = N3.frac (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P08AtanDown ^ 2) = (q11EdgeS002G032082P08AtanDown * q11EdgeS002G032082P08AtanDown) := pow_two q11EdgeS002G032082P08AtanDown
  have hBridge10 : (q11EdgeS002G032082P08AtanDown ^ 2) = N3.frac (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1652404289907070176169 : Int) * (1652404289907070176169 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2730439937303288820874058682177260695516561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P08AtanP1 * (q11EdgeS002G032082P08AtanDown ^ 2)) = N3.frac (2730439937303288820874058682177260695516561) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2730439937303288820874058682177260695516561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2730439937303288820874058682177260695516561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P08AtanP1 * (q11EdgeS002G032082P08AtanDown ^ 2)) = q11EdgeS002G032082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P08AtanDown ^ 2) 1 q11EdgeS002G032082P08AtanP1 q11EdgeS002G032082P08AtanP2 q11EdgeS002G032082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7e02d3526a830c3c : q11EdgeS002G032082P08AtanP3 = N3.frac (4511790665733546176366614800800714124947260306498175454727034809) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G032082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P08AtanP3_exact : (q11EdgeS002G032082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G032082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G032082P08AtanP3 = N3.frac (4511790665733546176366614800800714124947260306498175454727034809) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7e02d3526a830c3c
  have hBridge2 : q11EdgeS002G032082P08AtanP2 = N3.frac (2730439937303288820874058682177260695516561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_310e90980ffa177e
  have hBridge3 : q11EdgeS002G032082P08AtanDown = N3.frac (-40649776013) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-40649776013 : Int) * (-40649776013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1652404289907070176169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G032082P08AtanDown * q11EdgeS002G032082P08AtanDown) = N3.frac (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P08AtanDown ^ 2) = (q11EdgeS002G032082P08AtanDown * q11EdgeS002G032082P08AtanDown) := pow_two q11EdgeS002G032082P08AtanDown
  have hBridge10 : (q11EdgeS002G032082P08AtanDown ^ 2) = N3.frac (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2730439937303288820874058682177260695516561 : Int) * (1652404289907070176169 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (4511790665733546176366614800800714124947260306498175454727034809 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P08AtanP2 * (q11EdgeS002G032082P08AtanDown ^ 2)) = N3.frac (4511790665733546176366614800800714124947260306498175454727034809) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4511790665733546176366614800800714124947260306498175454727034809 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (4511790665733546176366614800800714124947260306498175454727034809 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P08AtanP2 * (q11EdgeS002G032082P08AtanDown ^ 2)) = q11EdgeS002G032082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P08AtanDown ^ 2) 2 q11EdgeS002G032082P08AtanP2 q11EdgeS002G032082P08AtanP3 q11EdgeS002G032082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6c61eb4227065c24 : q11EdgeS002G032082P08AtanP4 = N3.frac (7455302251220787787012322255063942286018201432833957776114678587840218949006625266721) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G032082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P08AtanP4_exact : (q11EdgeS002G032082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G032082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G032082P08AtanP4 = N3.frac (7455302251220787787012322255063942286018201432833957776114678587840218949006625266721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6c61eb4227065c24
  have hBridge2 : q11EdgeS002G032082P08AtanP3 = N3.frac (4511790665733546176366614800800714124947260306498175454727034809) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7e02d3526a830c3c
  have hBridge3 : q11EdgeS002G032082P08AtanDown = N3.frac (-40649776013) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-40649776013 : Int) * (-40649776013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1652404289907070176169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G032082P08AtanDown * q11EdgeS002G032082P08AtanDown) = N3.frac (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P08AtanDown ^ 2) = (q11EdgeS002G032082P08AtanDown * q11EdgeS002G032082P08AtanDown) := pow_two q11EdgeS002G032082P08AtanDown
  have hBridge10 : (q11EdgeS002G032082P08AtanDown ^ 2) = N3.frac (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4511790665733546176366614800800714124947260306498175454727034809 : Int) * (1652404289907070176169 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (7455302251220787787012322255063942286018201432833957776114678587840218949006625266721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P08AtanP3 * (q11EdgeS002G032082P08AtanDown ^ 2)) = N3.frac (7455302251220787787012322255063942286018201432833957776114678587840218949006625266721) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7455302251220787787012322255063942286018201432833957776114678587840218949006625266721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (7455302251220787787012322255063942286018201432833957776114678587840218949006625266721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P08AtanP3 * (q11EdgeS002G032082P08AtanDown ^ 2)) = q11EdgeS002G032082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P08AtanDown ^ 2) 3 q11EdgeS002G032082P08AtanP3 q11EdgeS002G032082P08AtanP4 q11EdgeS002G032082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2bb04cabecb34750 : q11EdgeS002G032082P08AtanP5 = N3.frac (12319173422471067551625962063398041000739590261418955813318022955309490005056659423444520974601784082971849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G032082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P08AtanP5_exact : (q11EdgeS002G032082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G032082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G032082P08AtanP5 = N3.frac (12319173422471067551625962063398041000739590261418955813318022955309490005056659423444520974601784082971849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2bb04cabecb34750
  have hBridge2 : q11EdgeS002G032082P08AtanP4 = N3.frac (7455302251220787787012322255063942286018201432833957776114678587840218949006625266721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6c61eb4227065c24
  have hBridge3 : q11EdgeS002G032082P08AtanDown = N3.frac (-40649776013) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-40649776013 : Int) * (-40649776013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1652404289907070176169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G032082P08AtanDown * q11EdgeS002G032082P08AtanDown) = N3.frac (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P08AtanDown ^ 2) = (q11EdgeS002G032082P08AtanDown * q11EdgeS002G032082P08AtanDown) := pow_two q11EdgeS002G032082P08AtanDown
  have hBridge10 : (q11EdgeS002G032082P08AtanDown ^ 2) = N3.frac (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7455302251220787787012322255063942286018201432833957776114678587840218949006625266721 : Int) * (1652404289907070176169 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (12319173422471067551625962063398041000739590261418955813318022955309490005056659423444520974601784082971849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P08AtanP4 * (q11EdgeS002G032082P08AtanDown ^ 2)) = N3.frac (12319173422471067551625962063398041000739590261418955813318022955309490005056659423444520974601784082971849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12319173422471067551625962063398041000739590261418955813318022955309490005056659423444520974601784082971849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (12319173422471067551625962063398041000739590261418955813318022955309490005056659423444520974601784082971849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P08AtanP4 * (q11EdgeS002G032082P08AtanDown ^ 2)) = q11EdgeS002G032082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P08AtanDown ^ 2) 4 q11EdgeS002G032082P08AtanP4 q11EdgeS002G032082P08AtanP5 q11EdgeS002G032082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_55323f02b950f11f : q11EdgeS002G032082P08AtanP6 = N3.frac (20356255011400355807292762544669073775060522917381659009546353465856262365253620832116282376032903694984471016623336185497666481) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G032082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P08AtanP6_exact : (q11EdgeS002G032082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G032082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G032082P08AtanP6 = N3.frac (20356255011400355807292762544669073775060522917381659009546353465856262365253620832116282376032903694984471016623336185497666481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_55323f02b950f11f
  have hBridge2 : q11EdgeS002G032082P08AtanP5 = N3.frac (12319173422471067551625962063398041000739590261418955813318022955309490005056659423444520974601784082971849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2bb04cabecb34750
  have hBridge3 : q11EdgeS002G032082P08AtanDown = N3.frac (-40649776013) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-40649776013 : Int) * (-40649776013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1652404289907070176169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G032082P08AtanDown * q11EdgeS002G032082P08AtanDown) = N3.frac (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P08AtanDown ^ 2) = (q11EdgeS002G032082P08AtanDown * q11EdgeS002G032082P08AtanDown) := pow_two q11EdgeS002G032082P08AtanDown
  have hBridge10 : (q11EdgeS002G032082P08AtanDown ^ 2) = N3.frac (1652404289907070176169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12319173422471067551625962063398041000739590261418955813318022955309490005056659423444520974601784082971849 : Int) * (1652404289907070176169 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (20356255011400355807292762544669073775060522917381659009546353465856262365253620832116282376032903694984471016623336185497666481 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P08AtanP5 * (q11EdgeS002G032082P08AtanDown ^ 2)) = N3.frac (20356255011400355807292762544669073775060522917381659009546353465856262365253620832116282376032903694984471016623336185497666481) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20356255011400355807292762544669073775060522917381659009546353465856262365253620832116282376032903694984471016623336185497666481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (20356255011400355807292762544669073775060522917381659009546353465856262365253620832116282376032903694984471016623336185497666481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P08AtanP5 * (q11EdgeS002G032082P08AtanDown ^ 2)) = q11EdgeS002G032082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P08AtanDown ^ 2) 5 q11EdgeS002G032082P08AtanP5 q11EdgeS002G032082P08AtanP6 q11EdgeS002G032082P08AtanP5_exact hBridge19
def q11EdgeS002G032082P08AtanSeries : QI := ⟨((-18090992061562518812342136541119093100037598622094383713044687479745452085713710576480898358420660243932874694437642597726884889005495420406883846242962681 : Rat) / (585 * 2 ^ 507)), ((-18090992061339516739059690957050930483979414629691615794408958482603082338345377936497599930806858994398871316437396056390409318484693846697441106082657031 : Rat) / (585 * 2 ^ 507))⟩
def q11EdgeS002G032082P08AtanShifted : QI := ⟨((4001244808379936242632610684814416126920171466493698689532362701068153232825441336804026427745572162255181213978745247167037423805335417020091610547460091869953932353111 : Rat) / (55789947509765625 * 2 ^ 507)), ((4001244808401203377658843267050390326454717296400130761949783403998391873633675585467869146343305212684842192966150446972429914224317443114889042159533746661181891060137 : Rat) / (55789947509765625 * 2 ^ 507))⟩
def q11EdgeS002G032082P08AtanPositive : QI := ⟨((32717145287829038559316363186926562888797148340540448830886722161571782947199924589249000570865576673169391310099642430478851690032816687438682024923041182543561602326103 : Rat) / (55789947509765625 * 2 ^ 507)), ((32717145287850305694459474034886367837474621170730337049791370378963398107896325674481217207364721748416356549585744769684468100752984177494685028744547390736657065222569 : Rat) / (55789947509765625 * 2 ^ 507))⟩
def q11EdgeS002G032082P08AtanValue : QI := ⟨((384725952349 : Rat) / 274877906944), ((769451904699 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_4f4800e8d832338e : q11EdgeS002G032082P08AtanSeries.lo = N3.frac (-18090992061562518812342136541119093100037598622094383713044687479745452085713710576480898358420660243932874694437642597726884889005495420406883846242962681) (((585 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G032082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3b7a7fb97b3e843c : q11EdgeS002G032082P08AtanSeries.hi = N3.frac (-18090992061339516739059690957050930483979414629691615794408958482603082338345377936497599930806858994398871316437396056390409318484693846697441106082657031) (((585 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G032082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P08AtanSeries_exact : atser q11EdgeS002G032082P08AtanRatio = q11EdgeS002G032082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G032082P08AtanRatio q11EdgeS002G032082P08AtanDown q11EdgeS002G032082P08AtanUp q11EdgeS002G032082P08AtanH0 q11EdgeS002G032082P08AtanP6 q11EdgeS002G032082P08AtanSeries
    q11EdgeS002G032082P08AtanDown_exact q11EdgeS002G032082P08AtanUp_exact q11EdgeS002G032082P08AtanH0_exact q11EdgeS002G032082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P08AtanDown = N3.frac (-40649776013) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G032082P08AtanUp = N3.frac (-81299552025) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G032082P08AtanH0 = N3.frac (113271646151180891073058199184498267370216264624312901453901885405912313339750073321747573953465372501719707387544417761) (((45 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_752ca02940ff80b4
  have hBridge7 : q11EdgeS002G032082P08AtanP6 = N3.frac (20356255011400355807292762544669073775060522917381659009546353465856262365253620832116282376032903694984471016623336185497666481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_55323f02b950f11f
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-40649776013 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40649776012 rfl
  have hBridge11 : q11EdgeS002G032082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt14 : (((45 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt15 : (-40649776013 : Int) * (113271646151180891073058199184498267370216264624312901453901885405912313339750073321747573953465372501719707387544417761 : Int) * (((45 * 2 ^ 429 : Nat) : Int) : Int) = (-4604467044669296757565567015762993830385877704347855038127253686628729123179512449929365762934520277346515562611581968073148966893 : Int) * 549755813888 * ((45 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G032082P08AtanDown * q11EdgeS002G032082P08AtanH0) = N3.frac (-4604467044669296757565567015762993830385877704347855038127253686628729123179512449929365762934520277346515562611581968073148966893) (((45 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G032082P08AtanDown) = N3.frac (40649776013) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-40649776013) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (40649776013 : Int) * (20356255011400355807292762544669073775060522917381659009546353465856262365253620832116282376032903694984471016623336185497666481 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (827477206676933225034954589356793756164382602110217743172402697127983308400921280762757555355996974719118818339029015529277961386827920253 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G032082P08AtanDown) * q11EdgeS002G032082P08AtanP6) = N3.frac (827477206676933225034954589356793756164382602110217743172402697127983308400921280762757555355996974719118818339029015529277961386827920253) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (827477206676933225034954589356793756164382602110217743172402697127983308400921280762757555355996974719118818339029015529277961386827920253 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (827477206676933225034954589356793756164382602110217743172402697127983308400921280762757555355996974719118818339029015529277961386827920253 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G032082P08AtanDown) * q11EdgeS002G032082P08AtanP6) / (13 : Rat)) = N3.frac (827477206676933225034954589356793756164382602110217743172402697127983308400921280762757555355996974719118818339029015529277961386827920253) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((45 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt33 : ((-4604467044669296757565567015762993830385877704347855038127253686628729123179512449929365762934520277346515562611581968073148966893 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (827477206676933225034954589356793756164382602110217743172402697127983308400921280762757555355996974719118818339029015529277961386827920253 : Int) * ((45 * 2 ^ 429 : Nat) : Int)) * (((585 * 2 ^ 507 : Nat) : Int) : Int) = (-18090992061562518812342136541119093100037598622094383713044687479745452085713710576480898358420660243932874694437642597726884889005495420406883846242962681 : Int) * ((45 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G032082P08AtanDown * q11EdgeS002G032082P08AtanH0) - (((-q11EdgeS002G032082P08AtanDown) * q11EdgeS002G032082P08AtanP6) / (13 : Rat))) = N3.frac (-18090992061562518812342136541119093100037598622094383713044687479745452085713710576480898358420660243932874694437642597726884889005495420406883846242962681) (((585 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((45 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt38 : ((-4604467044669296757565567015762993830385877704347855038127253686628729123179512449929365762934520277346515562611581968073148966893 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (827477206676933225034954589356793756164382602110217743172402697127983308400921280762757555355996974719118818339029015529277961386827920253 : Int) * ((45 * 2 ^ 429 : Nat) : Int)) * (((585 * 2 ^ 507 : Nat) : Int) : Int) = (-18090992061562444339393535617128839954124556510656328918610497560148566569470969057983142275505391595752892654709917877033234376394097785390359031730139911 : Int) * ((45 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G032082P08AtanDown * q11EdgeS002G032082P08AtanH0) + (((-q11EdgeS002G032082P08AtanDown) * q11EdgeS002G032082P08AtanP6) / (13 : Rat))) = N3.frac (-18090992061562444339393535617128839954124556510656328918610497560148566569470969057983142275505391595752892654709917877033234376394097785390359031730139911) (((585 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-81299552025 : Int) * 549755813888 - (-40649776013 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS002G032082P08AtanUp - q11EdgeS002G032082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt48 : ((-18090992061562444339393535617128839954124556510656328918610497560148566569470969057983142275505391595752892654709917877033234376394097785390359031730139911 : Int) * 1099511627776 + (1 : Int) * ((585 * 2 ^ 507 : Nat) : Int)) * (((585 * 2 ^ 507 : Nat) : Int) : Int) = (-18090992061339516739059690957050930483979414629691615794408958482603082338345377936497599930806858994398871316437396056390409318484693846697441106082657031 : Int) * ((585 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G032082P08AtanDown * q11EdgeS002G032082P08AtanH0) + (((-q11EdgeS002G032082P08AtanDown) * q11EdgeS002G032082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G032082P08AtanUp - q11EdgeS002G032082P08AtanDown)) = N3.frac (-18090992061339516739059690957050930483979414629691615794408958482603082338345377936497599930806858994398871316437396056390409318484693846697441106082657031) (((585 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G032082P08AtanSeries.lo = N3.frac (-18090992061562518812342136541119093100037598622094383713044687479745452085713710576480898358420660243932874694437642597726884889005495420406883846242962681) (((585 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4f4800e8d832338e
  have hBridge53 : q11EdgeS002G032082P08AtanSeries.hi = N3.frac (-18090992061339516739059690957050930483979414629691615794408958482603082338345377936497599930806858994398871316437396056390409318484693846697441106082657031) (((585 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3b7a7fb97b3e843c
  have hInt54 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt55 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt56 : (-18090992061562518812342136541119093100037598622094383713044687479745452085713710576480898358420660243932874694437642597726884889005495420406883846242962681 : Int) * ((585 * 2 ^ 507 : Nat) : Int) = (-18090992061562518812342136541119093100037598622094383713044687479745452085713710576480898358420660243932874694437642597726884889005495420406883846242962681 : Int) * ((585 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G032082P08AtanDown * q11EdgeS002G032082P08AtanH0) - (((-q11EdgeS002G032082P08AtanDown) * q11EdgeS002G032082P08AtanP6) / (13 : Rat))) = q11EdgeS002G032082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt59 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt60 : (-18090992061339516739059690957050930483979414629691615794408958482603082338345377936497599930806858994398871316437396056390409318484693846697441106082657031 : Int) * ((585 * 2 ^ 507 : Nat) : Int) = (-18090992061339516739059690957050930483979414629691615794408958482603082338345377936497599930806858994398871316437396056390409318484693846697441106082657031 : Int) * ((585 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G032082P08AtanDown * q11EdgeS002G032082P08AtanH0) + (((-q11EdgeS002G032082P08AtanDown) * q11EdgeS002G032082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G032082P08AtanUp - q11EdgeS002G032082P08AtanDown)) = q11EdgeS002G032082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_6e952d8b9715f678 : q11EdgeS002G032082P08AtanShifted.lo = N3.frac (4001244808379936242632610684814416126920171466493698689532362701068153232825441336804026427745572162255181213978745247167037423805335417020091610547460091869953932353111) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G032082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_395d7d5feb536d11 : q11EdgeS002G032082P08AtanShifted.hi = N3.frac (4001244808401203377658843267050390326454717296400130761949783403998391873633675585467869146343305212684842192966150446972429914224317443114889042159533746661181891060137) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G032082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P08AtanShifted_exact : atanS q11EdgeS002G032082P08AtanReduced = q11EdgeS002G032082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G032082P08AtanReduced q11EdgeS002G032082P08AtanRatio q11EdgeS002G032082P08AtanIndex q11EdgeS002G032082P08AtanSeries q11EdgeS002G032082P08AtanShifted
    q11EdgeS002G032082P08AtanIndex_exact q11EdgeS002G032082P08AtanRatio_exact q11EdgeS002G032082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G032082P08AtanSeries.lo = N3.frac (-18090992061562518812342136541119093100037598622094383713044687479745452085713710576480898358420660243932874694437642597726884889005495420406883846242962681) (((585 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4f4800e8d832338e
  have hBridge9 : q11EdgeS002G032082P08AtanSeries.hi = N3.frac (-18090992061339516739059690957050930483979414629691615794408958482603082338345377936497599930806858994398871316437396056390409318484693846697441106082657031) (((585 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3b7a7fb97b3e843c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt12 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt13 : ((244978663126864154172 : Int) * ((585 * 2 ^ 507 : Nat) : Int) + (-18090992061562518812342136541119093100037598622094383713044687479745452085713710576480898358420660243932874694437642597726884889005495420406883846242962681 : Int) * 1000000000000000000000) * (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) = (4001244808379936242632610684814416126920171466493698689532362701068153232825441336804026427745572162255181213978745247167037423805335417020091610547460091869953932353111 : Int) * 1000000000000000000000 * ((585 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G032082P08AtanSeries.lo) = N3.frac (4001244808379936242632610684814416126920171466493698689532362701068153232825441336804026427745572162255181213978745247167037423805335417020091610547460091869953932353111) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt17 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt18 : ((244978663126864154174 : Int) * ((585 * 2 ^ 507 : Nat) : Int) + (-18090992061339516739059690957050930483979414629691615794408958482603082338345377936497599930806858994398871316437396056390409318484693846697441106082657031 : Int) * 1000000000000000000000) * (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) = (4001244808401203377658843267050390326454717296400130761949783403998391873633675585467869146343305212684842192966150446972429914224317443114889042159533746661181891060137 : Int) * 1000000000000000000000 * ((585 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G032082P08AtanSeries.hi) = N3.frac (4001244808401203377658843267050390326454717296400130761949783403998391873633675585467869146343305212684842192966150446972429914224317443114889042159533746661181891060137) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G032082P08AtanShifted.lo = N3.frac (4001244808379936242632610684814416126920171466493698689532362701068153232825441336804026427745572162255181213978745247167037423805335417020091610547460091869953932353111) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6e952d8b9715f678
  have hBridge21 : q11EdgeS002G032082P08AtanShifted.hi = N3.frac (4001244808401203377658843267050390326454717296400130761949783403998391873633675585467869146343305212684842192966150446972429914224317443114889042159533746661181891060137) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_395d7d5feb536d11
  have hInt22 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt23 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt24 : (4001244808379936242632610684814416126920171466493698689532362701068153232825441336804026427745572162255181213978745247167037423805335417020091610547460091869953932353111 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) = (4001244808379936242632610684814416126920171466493698689532362701068153232825441336804026427745572162255181213978745247167037423805335417020091610547460091869953932353111 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G032082P08AtanSeries.lo) = q11EdgeS002G032082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt27 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt28 : (4001244808401203377658843267050390326454717296400130761949783403998391873633675585467869146343305212684842192966150446972429914224317443114889042159533746661181891060137 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) = (4001244808401203377658843267050390326454717296400130761949783403998391873633675585467869146343305212684842192966150446972429914224317443114889042159533746661181891060137 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G032082P08AtanSeries.hi) = q11EdgeS002G032082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G032082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_628d9ece37c94ca9 : q11EdgeS002G032082P08AtanPositive.lo = N3.frac (32717145287829038559316363186926562888797148340540448830886722161571782947199924589249000570865576673169391310099642430478851690032816687438682024923041182543561602326103) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G032082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e7d5a2b14cebd84f : q11EdgeS002G032082P08AtanPositive.hi = N3.frac (32717145287850305694459474034886367837474621170730337049791370378963398107896325674481217207364721748416356549585744769684468100752984177494685028744547390736657065222569) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G032082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P08AtanPositive_exact : atanP q11EdgeS002G032082P08AtanMagnitude = q11EdgeS002G032082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G032082P08AtanMagnitude q11EdgeS002G032082P08AtanReduced q11EdgeS002G032082P08AtanShifted q11EdgeS002G032082P08AtanPositive
    q11EdgeS002G032082P08AtanReduced_exact q11EdgeS002G032082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P08AtanMagnitude = N3.frac (5729615310698749089791) (990438774350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt7 : (1 : Int) * 990438774350000000000 < (5729615310698749089791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4739176536348749089790 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G032082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G032082P08AtanShifted.lo = N3.frac (4001244808379936242632610684814416126920171466493698689532362701068153232825441336804026427745572162255181213978745247167037423805335417020091610547460091869953932353111) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6e952d8b9715f678
  have hBridge24 : q11EdgeS002G032082P08AtanShifted.hi = N3.frac (4001244808401203377658843267050390326454717296400130761949783403998391873633675585467869146343305212684842192966150446972429914224317443114889042159533746661181891060137) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_395d7d5feb536d11
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt32 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt33 : ((157079632679489661923 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) - (4001244808401203377658843267050390326454717296400130761949783403998391873633675585467869146343305212684842192966150446972429914224317443114889042159533746661181891060137 : Int) * 100000000000000000000) * (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) = (32717145287829038559316363186926562888797148340540448830886722161571782947199924589249000570865576673169391310099642430478851690032816687438682024923041182543561602326103 : Int) * 100000000000000000000 * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G032082P08AtanShifted.hi) = N3.frac (32717145287829038559316363186926562888797148340540448830886722161571782947199924589249000570865576673169391310099642430478851690032816687438682024923041182543561602326103) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt42 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt43 : ((314159265358979323847 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) - (4001244808379936242632610684814416126920171466493698689532362701068153232825441336804026427745572162255181213978745247167037423805335417020091610547460091869953932353111 : Int) * 200000000000000000000) * (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) = (32717145287850305694459474034886367837474621170730337049791370378963398107896325674481217207364721748416356549585744769684468100752984177494685028744547390736657065222569 : Int) * 200000000000000000000 * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G032082P08AtanShifted.lo) = N3.frac (32717145287850305694459474034886367837474621170730337049791370378963398107896325674481217207364721748416356549585744769684468100752984177494685028744547390736657065222569) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G032082P08AtanPositive.lo = N3.frac (32717145287829038559316363186926562888797148340540448830886722161571782947199924589249000570865576673169391310099642430478851690032816687438682024923041182543561602326103) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_628d9ece37c94ca9
  have hBridge46 : q11EdgeS002G032082P08AtanPositive.hi = N3.frac (32717145287850305694459474034886367837474621170730337049791370378963398107896325674481217207364721748416356549585744769684468100752984177494685028744547390736657065222569) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e7d5a2b14cebd84f
  have hInt47 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt48 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt49 : (32717145287829038559316363186926562888797148340540448830886722161571782947199924589249000570865576673169391310099642430478851690032816687438682024923041182543561602326103 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) = (32717145287829038559316363186926562888797148340540448830886722161571782947199924589249000570865576673169391310099642430478851690032816687438682024923041182543561602326103 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G032082P08AtanShifted.hi) = q11EdgeS002G032082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt52 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt53 : (32717145287850305694459474034886367837474621170730337049791370378963398107896325674481217207364721748416356549585744769684468100752984177494685028744547390736657065222569 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) = (32717145287850305694459474034886367837474621170730337049791370378963398107896325674481217207364721748416356549585744769684468100752984177494685028744547390736657065222569 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G032082P08AtanShifted.lo) = q11EdgeS002G032082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G032082P08AtanValue_exact : atanI q11EdgeS002G032082P08AtanArgument = q11EdgeS002G032082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G032082P08AtanArgument q11EdgeS002G032082P08AtanMagnitude q11EdgeS002G032082P08AtanPositive q11EdgeS002G032082P08AtanValue
    q11EdgeS002G032082P08AtanMagnitude_exact q11EdgeS002G032082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P08AtanArgument = N3.frac (5729615310698749089791) (990438774350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt7 : (0 : Int) * 990438774350000000000 ≤ (5729615310698749089791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5729615310698749089791 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G032082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G032082P08AtanPositive.lo = N3.frac (32717145287829038559316363186926562888797148340540448830886722161571782947199924589249000570865576673169391310099642430478851690032816687438682024923041182543561602326103) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_628d9ece37c94ca9
  have hBridge10 : q11EdgeS002G032082P08AtanPositive.hi = N3.frac (32717145287850305694459474034886367837474621170730337049791370378963398107896325674481217207364721748416356549585744769684468100752984177494685028744547390736657065222569) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e7d5a2b14cebd84f
  have hInt11 : 0 < ((55789947509765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt12 : (1538903809396 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) ≤ (32717145287829038559316363186926562888797148340540448830886722161571782947199924589249000570865576673169391310099642430478851690032816687438682024923041182543561602326103 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4579196752839856259260999253180273943164952464035889681808647783883154687373322848412545622885462967685008571173730099729120130901273892763764551107373402104297504636928 rfl
  have hInt13 : (32717145287829038559316363186926562888797148340540448830886722161571782947199924589249000570865576673169391310099642430478851690032816687438682024923041182543561602326103 : Int) * 1099511627776 < ((1538903809396 : Int)+1) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18796456391926293569324400803510955354280550428239414295824719529791628892909082115048306476853964912359775489063362692511994310985236787609736286780626597895702495363071 rfl
  have hBridge14 : (rdn q11EdgeS002G032082P08AtanPositive.lo) = N3.frac (1538903809396) 1099511627776 := root129_rdn_cert (1538903809396 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((55789947509765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt16 : ((1538903809398 : Int)-1) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) < (32717145287850305694459474034886367837474621170730337049791370378963398107896325674481217207364721748416356549585744769684468100752984177494685028744547390736657065222569 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4587005987407689583364386936317334589817080315095762941086778661268146075738346838794389240310790759094277220625239819877939111846919344520103239699313535557840922476543 rfl
  have hInt17 : (32717145287850305694459474034886367837474621170730337049791370378963398107896325674481217207364721748416356549585744769684468100752984177494685028744547390736657065222569 : Int) * 1099511627776 ≤ (1538903809398 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18788647157358460245221013120373894707628422577179541036546588652406637504544058124666462859428637120950506839611852972363175330039591335853397598188686464442159077523456 rfl
  have hBridge18 : (rup q11EdgeS002G032082P08AtanPositive.hi) = N3.frac (1538903809398) 1099511627776 := root129_rup_cert (1538903809398 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G032082P08AtanValue.lo = N3.frac (384725952349) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G032082P08AtanValue.hi = N3.frac (769451904699) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1538903809396 : Int) * 274877906944 = (384725952349 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G032082P08AtanPositive.lo) = q11EdgeS002G032082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1538903809398 : Int) * 549755813888 = (769451904699 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G032082P08AtanPositive.hi) = q11EdgeS002G032082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G032082P08 : EV := ⟨⟨((-768591084673 : Rat) / 1099511627776), ((-768591084645 : Rat) / 1099511627776)⟩, ⟨((39438881521 : Rat) / 274877906944), ((315511052215 : Rat) / 2199023255552)⟩, ⟨((384725952349 : Rat) / 274877906944), ((769451904699 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G032082P08AtU_exact : edge q11EdgeS002G032082P08U q11EdgeS002G032082Y = q11EdgeS002G032082P08 := by
  refine q11Edge082_exact q11EdgeS002G032082P08U q11EdgeS002G032082Y q11EdgeS002G032082P08LogArgument q11EdgeS002G032082P08AtanArgument q11EdgeS002G032082P08LogValue q11EdgeS002G032082P08AtanValue q11EdgeS002G032082P08
    q11EdgeS002G032082P08LogArgument_exact q11EdgeS002G032082P08AtanArgument_exact q11EdgeS002G032082P08LogValue_exact q11EdgeS002G032082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P08U = N3.frac (5729615310698749089791) (5037412290602236045000) := rfl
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
  have hInt18 : (0 : Int) * 5037412290602236045000 ≤ (5729615310698749089791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5729615310698749089791 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G032082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1007482458120447209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007482458120447208 rfl
  have hInt22 : (0 : Int) * 1007482458120447209 ≤ (198087754870000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198087754870000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G032082P08LogValue.lo = N3.frac (39438881521) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G032082P08LogValue.hi = N3.frac (315511052215) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (39438881521 : Int) * (274877906944 : Int) = (39438881521 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P08LogValue.lo) = N3.frac (39438881521) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (315511052215 : Int) * (2199023255552 : Int) = (315511052215 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P08LogValue.hi) = N3.frac (315511052215) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G032082P08AtanValue.lo = N3.frac (384725952349) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G032082P08AtanValue.hi = N3.frac (769451904699) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((39438881521 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-235439025423 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P08LogValue.lo) - (1 : Rat)) = N3.frac (-235439025423) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1384673346854723325295832596480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5729615310698749089791 : Int) * (-235439025423 : Int) * (1384673346854723325295832596480000 : Int) = (-1348975044799612830845601358756593 : Int) * 5037412290602236045000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P08LogValue.lo) - (1 : Rat))) = N3.frac (-1348975044799612830845601358756593) (1384673346854723325295832596480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2163552104460505195774738432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (198087754870000000 : Int) * (384725952349 : Int) * (2163552104460505195774738432 : Int) = (595386719851843849137734375 : Int) * 1007482458120447209 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G032082Y * q11EdgeS002G032082P08AtanValue.lo) = N3.frac (595386719851843849137734375) (2163552104460505195774738432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1384673346854723325295832596480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2163552104460505195774738432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1384673346854723325295832596480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1348975044799612830845601358756593 : Int) * 2163552104460505195774738432 + (595386719851843849137734375 : Int) * 1384673346854723325295832596480000) * (1384673346854723325295832596480000 : Int) = (-967927544094432767397451358756593 : Int) * 1384673346854723325295832596480000 * 2163552104460505195774738432 := rfl
  have hBridge57 : ((q11EdgeS002G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P08AtanValue.lo)) = N3.frac (-967927544094432767397451358756593) (1384673346854723325295832596480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((315511052215 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1883512203337 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1883512203337) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11077386774837786602366660771840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5729615310698749089791 : Int) * (-1883512203337 : Int) * (11077386774837786602366660771840000 : Int) = (-10791800358127610727161969662832567 : Int) * 5037412290602236045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P08LogValue.hi) - (1 : Rat))) = N3.frac (-10791800358127610727161969662832567) (11077386774837786602366660771840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4327104208921010391549476864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (198087754870000000 : Int) * (769451904699 : Int) * (4327104208921010391549476864 : Int) = (1190773439705235258860390625 : Int) * 1007482458120447209 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G032082Y * q11EdgeS002G032082P08AtanValue.hi) = N3.frac (1190773439705235258860390625) (4327104208921010391549476864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11077386774837786602366660771840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4327104208921010391549476864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11077386774837786602366660771840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10791800358127610727161969662832567 : Int) * 4327104208921010391549476864 + (1190773439705235258860390625 : Int) * 11077386774837786602366660771840000) * (11077386774837786602366660771840000 : Int) = (-7743420352482208464479369662832567 : Int) * 11077386774837786602366660771840000 * 4327104208921010391549476864 := rfl
  have hBridge77 : ((q11EdgeS002G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P08AtanValue.hi)) = N3.frac (-7743420352482208464479369662832567) (11077386774837786602366660771840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1384673346854723325295832596480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-768591084673 : Int) * 1384673346854723325295832596480000 ≤ (-967927544094432767397451358756593 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 369165601873267314948600949112832 rfl
  have hInt80 : (-967927544094432767397451358756593 : Int) * 1099511627776 < ((-768591084673 : Int)+1) * 1384673346854723325295832596480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1015507744981456010347231647367167 rfl
  have hBridge81 : (rdn ((q11EdgeS002G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P08AtanValue.lo))) = N3.frac (-768591084673) 1099511627776 := root129_rdn_cert (-768591084673 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11077386774837786602366660771840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-768591084645 : Int)-1) * 11077386774837786602366660771840000 < (-7743420352482208464479369662832567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4309474559801698866177104054059007 rfl
  have hInt84 : (-7743420352482208464479369662832567 : Int) * 1099511627776 ≤ (-768591084645 : Int) * 11077386774837786602366660771840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6767912215036087736189556717780992 rfl
  have hBridge85 : (rup ((q11EdgeS002G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P08AtanValue.hi))) = N3.frac (-768591084645) 1099511627776 := root129_rup_cert (-768591084645 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G032082P08.g.lo = N3.frac (-768591084673) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-768591084673 : Int) * 1099511627776 = (-768591084673 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P08AtanValue.lo))) = q11EdgeS002G032082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G032082P08.g.hi = N3.frac (-768591084645) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-768591084645 : Int) * 1099511627776 = (-768591084645 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P08AtanValue.hi))) = q11EdgeS002G032082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G032082P08.l.lo = N3.frac (39438881521) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (39438881521 : Int) * 274877906944 = (39438881521 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P08LogValue.lo) = q11EdgeS002G032082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G032082P08.l.hi = N3.frac (315511052215) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (315511052215 : Int) * 2199023255552 = (315511052215 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P08LogValue.hi) = q11EdgeS002G032082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G032082P08.a.lo = N3.frac (384725952349) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (384725952349 : Int) * 274877906944 = (384725952349 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G032082P08AtanValue.lo = q11EdgeS002G032082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G032082P08.a.hi = N3.frac (769451904699) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (769451904699 : Int) * 549755813888 = (769451904699 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G032082P08AtanValue.hi = q11EdgeS002G032082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G032082P08_exact : edge (q11EdgeS002G032082X - pinnedEdge 8) q11EdgeS002G032082Y = q11EdgeS002G032082P08 := by
  rw [q11EdgeS002G032082P08U_exact]
  exact q11EdgeS002G032082P08AtU_exact

end Li2Lean.P0.Q11Data
end
