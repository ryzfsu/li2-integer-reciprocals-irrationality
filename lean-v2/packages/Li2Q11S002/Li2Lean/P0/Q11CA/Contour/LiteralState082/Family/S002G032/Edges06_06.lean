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
def q11EdgeS002G032082P06U : Rat := ((6988968383349308101041 : Rat) / 5037412290602236045000)
def q11EdgeS002G032082P06LogArgument : Rat := ((49826648029192171455247152922858869465283681 : Rat) / 25375522585510466609490674353897242025000000)
def q11EdgeS002G032082P06AtanArgument : Rat := ((6988968383349308101041 : Rat) / 990438774350000000000)
theorem q11EdgeS002G032082P06U_exact : q11EdgeS002G032082X - pinnedEdge 6 = q11EdgeS002G032082P06U := by
  have hBridge1 : q11EdgeS002G032082X = N3.frac (12026380673951544146041) (5037412290602236045000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026380673951544146041 : Int) * 32 - (32 : Int) * 5037412290602236045000) * (5037412290602236045000 : Int) = (6988968383349308101041 : Int) * 5037412290602236045000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G032082X - pinnedEdge 6) = N3.frac (6988968383349308101041) (5037412290602236045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G032082P06U = N3.frac (6988968383349308101041) (5037412290602236045000) := rfl
  have hInt9 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6988968383349308101041 : Int) * 5037412290602236045000 = (6988968383349308101041 : Int) * 5037412290602236045000 := rfl
  have hBridge12 : (q11EdgeS002G032082X - pinnedEdge 6) = q11EdgeS002G032082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G032082P06LogArgument_exact : q11EdgeS002G032082P06U ^ 2 + q11EdgeS002G032082Y ^ 2 = q11EdgeS002G032082P06LogArgument := by
  have hBridge1 : q11EdgeS002G032082P06U = N3.frac (6988968383349308101041) (5037412290602236045000) := rfl
  have hInt2 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6988968383349308101041 : Int) * (6988968383349308101041 : Int) * (25375522585510466609490674353897242025000000 : Int) = (48845679063456241237324652922858869465283681 : Int) * 5037412290602236045000 * 5037412290602236045000 := rfl
  have hBridge6 : (q11EdgeS002G032082P06U * q11EdgeS002G032082P06U) = N3.frac (48845679063456241237324652922858869465283681) (25375522585510466609490674353897242025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P06U ^ 2) = (q11EdgeS002G032082P06U * q11EdgeS002G032082P06U) := pow_two q11EdgeS002G032082P06U
  have hBridge8 : (q11EdgeS002G032082P06U ^ 2) = N3.frac (48845679063456241237324652922858869465283681) (25375522585510466609490674353897242025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((48845679063456241237324652922858869465283681 : Int) * 1015020903420418664379626974155889681 + (39238758629437208716900000000000000 : Int) * 25375522585510466609490674353897242025000000) * (25375522585510466609490674353897242025000000 : Int) = (49826648029192171455247152922858869465283681 : Int) * 25375522585510466609490674353897242025000000 * 1015020903420418664379626974155889681 := rfl
  have hBridge21 : ((q11EdgeS002G032082P06U ^ 2) + (q11EdgeS002G032082Y ^ 2)) = N3.frac (49826648029192171455247152922858869465283681) (25375522585510466609490674353897242025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G032082P06LogArgument = N3.frac (49826648029192171455247152922858869465283681) (25375522585510466609490674353897242025000000) := rfl
  have hInt23 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49826648029192171455247152922858869465283681 : Int) * 25375522585510466609490674353897242025000000 = (49826648029192171455247152922858869465283681 : Int) * 25375522585510466609490674353897242025000000 := rfl
  have hBridge26 : ((q11EdgeS002G032082P06U ^ 2) + (q11EdgeS002G032082Y ^ 2)) = q11EdgeS002G032082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G032082P06AtanArgument_exact : q11EdgeS002G032082P06U / q11EdgeS002G032082Y = q11EdgeS002G032082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G032082P06U = N3.frac (6988968383349308101041) (5037412290602236045000) := rfl
  have hBridge2 : q11EdgeS002G032082Y = N3.frac (198087754870000000) (1007482458120447209) := rfl
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (198087754870000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6988968383349308101041 : Int) * 1007482458120447209 * (990438774350000000000 : Int) = (6988968383349308101041 : Int) * 5037412290602236045000 * (198087754870000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G032082P06U / q11EdgeS002G032082Y) = N3.frac (6988968383349308101041) (990438774350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G032082P06AtanArgument = N3.frac (6988968383349308101041) (990438774350000000000) := rfl
  have hInt10 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6988968383349308101041 : Int) * 990438774350000000000 = (6988968383349308101041 : Int) * 990438774350000000000 := rfl
  have hBridge13 : (q11EdgeS002G032082P06U / q11EdgeS002G032082Y) = q11EdgeS002G032082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G032082P06LogK : Int := 1
def q11EdgeS002G032082P06LogDown : Rat := ((134935592697 : Rat) / 137438953472)
def q11EdgeS002G032082P06LogUp : Rat := ((1079484741577 : Rat) / 1099511627776)
def q11EdgeS002G032082P06LogY : Rat := ((-2503360775 : Rat) / 272374546169)
theorem q11EdgeS002G032082P06LogK_exact : logRed q11EdgeS002G032082P06LogArgument = q11EdgeS002G032082P06LogK := by
  have hBridge1 : q11EdgeS002G032082P06LogArgument = N3.frac (49826648029192171455247152922858869465283681) (25375522585510466609490674353897242025000000) := rfl
  have hInt2 : (25375522585510466609490674353897242025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4050192011217217335775643697328927333013279 : Int) * 49826648029192171455247152922858869465283681 + (7952840817899024941762954325044947691844811 : Int) * 25375522585510466609490674353897242025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G032082P06LogArgument.num = (49826648029192171455247152922858869465283681 : Int) ∧ q11EdgeS002G032082P06LogArgument.den = (25375522585510466609490674353897242025000000 : Nat) := N3.canonical hInt2 (-4050192011217217335775643697328927333013279) (7952840817899024941762954325044947691844811) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49826648029192171455247152922858869465283681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49826648029192171455247152922858869465283681 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49826648029192171455247152922858869465283681 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25375522585510466609490674353897242025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25375522585510466609490674353897242025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25375522585510466609490674353897242025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50751045171020933218981348707794484050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49826648029192171455247152922858869465283681 : Int) * 1 * (50751045171020933218981348707794484050000000 : Int) = (49826648029192171455247152922858869465283681 : Int) * 25375522585510466609490674353897242025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G032082P06LogArgument / pow2z (1 : Int)) = N3.frac (49826648029192171455247152922858869465283681) (50751045171020933218981348707794484050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50751045171020933218981348707794484050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50751045171020933218981348707794484049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49826648029192171455247152922858869465283681 : Int) * 3 ≤ (4 : Int) * 50751045171020933218981348707794484050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53524236596507218510183936062601327804148957 rfl
  have hBridge42 : (q11EdgeS002G032082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50751045171020933218981348707794484050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50751045171020933218981348707794484049999999 rfl
  have hInt45 : (2 : Int) * 50751045171020933218981348707794484050000000 ≤ (49826648029192171455247152922858869465283681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47977853745534647927778761352987640295851043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G032082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G032082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G032082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49826648029192171455247152922858869465283681 : Int) - (Nat.log2 25375522585510466609490674353897242025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G032082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G032082P06LogDown_exact : rdn (q11EdgeS002G032082P06LogArgument / pow2z q11EdgeS002G032082P06LogK) = q11EdgeS002G032082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G032082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G032082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G032082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P06LogArgument = N3.frac (49826648029192171455247152922858869465283681) (25375522585510466609490674353897242025000000) := rfl
  have hInt10 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50751045171020933218981348707794484050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49826648029192171455247152922858869465283681 : Int) * 1 * (50751045171020933218981348707794484050000000 : Int) = (49826648029192171455247152922858869465283681 : Int) * 25375522585510466609490674353897242025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P06LogArgument / pow2z q11EdgeS002G032082P06LogK) = N3.frac (49826648029192171455247152922858869465283681) (50751045171020933218981348707794484050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50751045171020933218981348707794484050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1079484741576 : Int) * 50751045171020933218981348707794484050000000 ≤ (49826648029192171455247152922858869465283681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47471983096444818804681573660658955119123456 rfl
  have hInt18 : (49826648029192171455247152922858869465283681 : Int) * 1099511627776 < ((1079484741576 : Int)+1) * 50751045171020933218981348707794484050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3279062074576114414299775047135528930876543 rfl
  have hBridge19 : (rdn (q11EdgeS002G032082P06LogArgument / pow2z q11EdgeS002G032082P06LogK)) = N3.frac (1079484741576) 1099511627776 := root129_rdn_cert (1079484741576 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G032082P06LogDown = N3.frac (134935592697) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1079484741576 : Int) * 137438953472 = (134935592697 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G032082P06LogArgument / pow2z q11EdgeS002G032082P06LogK)) = q11EdgeS002G032082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G032082P06LogUp_exact : rup (q11EdgeS002G032082P06LogArgument / pow2z q11EdgeS002G032082P06LogK) = q11EdgeS002G032082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G032082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G032082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G032082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P06LogArgument = N3.frac (49826648029192171455247152922858869465283681) (25375522585510466609490674353897242025000000) := rfl
  have hInt10 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50751045171020933218981348707794484050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49826648029192171455247152922858869465283681 : Int) * 1 * (50751045171020933218981348707794484050000000 : Int) = (49826648029192171455247152922858869465283681 : Int) * 25375522585510466609490674353897242025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P06LogArgument / pow2z q11EdgeS002G032082P06LogK) = N3.frac (49826648029192171455247152922858869465283681) (50751045171020933218981348707794484050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50751045171020933218981348707794484050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1079484741577 : Int)-1) * 50751045171020933218981348707794484050000000 < (49826648029192171455247152922858869465283681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47471983096444818804681573660658955119123455 rfl
  have hInt18 : (49826648029192171455247152922858869465283681 : Int) * 1099511627776 ≤ (1079484741577 : Int) * 50751045171020933218981348707794484050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3279062074576114414299775047135528930876544 rfl
  have hBridge19 : (rup (q11EdgeS002G032082P06LogArgument / pow2z q11EdgeS002G032082P06LogK)) = N3.frac (1079484741577) 1099511627776 := root129_rup_cert (1079484741577 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G032082P06LogUp = N3.frac (1079484741577) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1079484741577 : Int) * 1099511627776 = (1079484741577 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G032082P06LogArgument / pow2z q11EdgeS002G032082P06LogK)) = q11EdgeS002G032082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G032082P06LogY_exact : logCoordinate q11EdgeS002G032082P06LogDown = q11EdgeS002G032082P06LogY := by
  have hBridge1 : q11EdgeS002G032082P06LogDown = N3.frac (134935592697) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((134935592697 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-2503360775 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G032082P06LogDown - (1 : Rat)) = N3.frac (-2503360775) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((134935592697 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (272374546169 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G032082P06LogDown + (1 : Rat)) = N3.frac (272374546169) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (272374546169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (272374546169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-2503360775 : Int) * 137438953472 * (272374546169 : Int) = (-2503360775 : Int) * 137438953472 * (272374546169 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G032082P06LogDown - (1 : Rat)) / (q11EdgeS002G032082P06LogDown + (1 : Rat))) = N3.frac (-2503360775) (272374546169) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G032082P06LogDown = ((q11EdgeS002G032082P06LogDown - (1 : Rat)) / (q11EdgeS002G032082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G032082P06LogDown = N3.frac (-2503360775) (272374546169) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G032082P06LogY = N3.frac (-2503360775) (272374546169) := rfl
  have hInt23 : (272374546169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (272374546169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-2503360775 : Int) * 272374546169 = (-2503360775 : Int) * 272374546169 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G032082P06LogDown = q11EdgeS002G032082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G032082P06LogH0 : Rat := ((1557437616750103054272031461789494333949335372718500522183302613976876040415954461788461916687742000116575173836353468 : Rat) / 1557393762364066440622436884769891946733659106726445297077669849733693173757607925640493530615790035542532086298709093)
def q11EdgeS002G032082P06LogH1 : Rat := ((6997874494191128090840700931270495577592259333334786714956273080233127757368036988944970891271 : Rat) / 20992559445661914375942532918664238495022210194021869515794909721739373815665741279022897565813)
def q11EdgeS002G032082P06LogH2 : Rat := ((282981834376326464859253377169105736309194953442814958701152685825658208 : Rat) / 1414823799636585705118757298215701210164153768044567972247865606817056665)
def q11EdgeS002G032082P06LogH3 : Rat := ((544916310651150693131012076552905225926687892879 : Rat) / 3814163564379968572106022980828572994541604597653)
def q11EdgeS002G032082P06LogH4 : Rat := ((816123228744984115747796 : Rat) / 7344601446676102545079539)
def q11EdgeS002G032082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G032082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G032082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G032082P06LogP1 : Rat := ((6266815169808600625 : Rat) / 74187893400768712576561)
def q11EdgeS002G032082P06LogP2 : Rat := ((39272972372543199886479596220750390625 : Rat) / 5503843527243821893370884532220163051286586721)
def q11EdgeS002G032082P06LogP3 : Rat := ((246116459027727794162435575872900951085271794453369140625 : Rat) / 408318556893675528172801529066580435833810611268273585064319078446481)
def q11EdgeS002G032082P06LogP4 : Rat := ((1542366358974541454652668503555162854468770923578868994915109961090087890625 : Rat) / 30292293572383714828199903201535697684014733324706882418174472902942819358825023490653531841)
def q11EdgeS002G032082P06LogP5 : Rat := ((9665724895824114074682457183728581914542752466770428196985495677543842304993133640289306640625 : Rat) / 2247321446412794286612463037185991265127935218941479505162582755748474998207226443925676090354675375963249763778801)
def q11EdgeS002G032082P06LogP6 : Rat := ((60573311404347214031047860068042828676214254024232054099344884356615778540271643690528104886207640171051025390625 : Rat) / 166724043903733739190767227301052082320452014285327477518736839513637004670943704481537502209681105038566951341386320860974576728381283361)
theorem q11EdgeS002G032082P06LogH6_exact : hsum (q11EdgeS002G032082P06LogY ^ 2) 6 0 = q11EdgeS002G032082P06LogH6 := by
  have hBridge1 : q11EdgeS002G032082P06LogY = N3.frac (-2503360775) (272374546169) := rfl
  have hInt2 : (272374546169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (272374546169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74187893400768712576561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2503360775 : Int) * (-2503360775 : Int) * (74187893400768712576561 : Int) = (6266815169808600625 : Int) * 272374546169 * 272374546169 := rfl
  have hBridge6 : (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogY) = N3.frac (6266815169808600625) (74187893400768712576561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P06LogY ^ 2) = (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogY) := pow_two q11EdgeS002G032082P06LogY
  have hBridge8 : (q11EdgeS002G032082P06LogY ^ 2) = N3.frac (6266815169808600625) (74187893400768712576561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G032082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G032082P06LogH5_exact : hsum (q11EdgeS002G032082P06LogY ^ 2) 5 1 = q11EdgeS002G032082P06LogH5 := by
  have hBridge1 : q11EdgeS002G032082P06LogY = N3.frac (-2503360775) (272374546169) := rfl
  have hInt2 : (272374546169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (272374546169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74187893400768712576561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2503360775 : Int) * (-2503360775 : Int) * (74187893400768712576561 : Int) = (6266815169808600625 : Int) * 272374546169 * 272374546169 := rfl
  have hBridge6 : (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogY) = N3.frac (6266815169808600625) (74187893400768712576561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P06LogY ^ 2) = (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogY) := pow_two q11EdgeS002G032082P06LogY
  have hBridge8 : (q11EdgeS002G032082P06LogY ^ 2) = N3.frac (6266815169808600625) (74187893400768712576561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (74187893400768712576561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6266815169808600625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 74187893400768712576561 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G032082P06LogY ^ 2) * q11EdgeS002G032082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G032082P06LogY ^ 2) * q11EdgeS002G032082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G032082P06LogY ^ 2) * q11EdgeS002G032082P06LogH6)) = q11EdgeS002G032082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P06LogY ^ 2) 5 0 q11EdgeS002G032082P06LogH6 q11EdgeS002G032082P06LogH5 q11EdgeS002G032082P06LogH6_exact hBridge32
theorem q11EdgeS002G032082P06LogH4_exact : hsum (q11EdgeS002G032082P06LogY ^ 2) 4 2 = q11EdgeS002G032082P06LogH4 := by
  have hBridge1 : q11EdgeS002G032082P06LogY = N3.frac (-2503360775) (272374546169) := rfl
  have hInt2 : (272374546169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (272374546169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74187893400768712576561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2503360775 : Int) * (-2503360775 : Int) * (74187893400768712576561 : Int) = (6266815169808600625 : Int) * 272374546169 * 272374546169 := rfl
  have hBridge6 : (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogY) = N3.frac (6266815169808600625) (74187893400768712576561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P06LogY ^ 2) = (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogY) := pow_two q11EdgeS002G032082P06LogY
  have hBridge8 : (q11EdgeS002G032082P06LogY ^ 2) = N3.frac (6266815169808600625) (74187893400768712576561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P06LogH4 = N3.frac (816123228744984115747796) (7344601446676102545079539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (74187893400768712576561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (816066827408455838342171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6266815169808600625 : Int) * (1 : Int) * (816066827408455838342171 : Int) = (6266815169808600625 : Int) * 74187893400768712576561 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G032082P06LogY ^ 2) * q11EdgeS002G032082P06LogH5) = N3.frac (6266815169808600625) (816066827408455838342171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (816066827408455838342171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7344601446676102545079539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 816066827408455838342171 + (6266815169808600625 : Int) * 9) * (7344601446676102545079539 : Int) = (816123228744984115747796 : Int) * 9 * 816066827408455838342171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G032082P06LogY ^ 2) * q11EdgeS002G032082P06LogH5)) = N3.frac (816123228744984115747796) (7344601446676102545079539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7344601446676102545079539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7344601446676102545079539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (816123228744984115747796 : Int) * 7344601446676102545079539 = (816123228744984115747796 : Int) * 7344601446676102545079539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G032082P06LogY ^ 2) * q11EdgeS002G032082P06LogH5)) = q11EdgeS002G032082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P06LogY ^ 2) 4 1 q11EdgeS002G032082P06LogH5 q11EdgeS002G032082P06LogH4 q11EdgeS002G032082P06LogH5_exact hBridge32
theorem q11EdgeS002G032082P06LogH3_exact : hsum (q11EdgeS002G032082P06LogY ^ 2) 3 3 = q11EdgeS002G032082P06LogH3 := by
  have hBridge1 : q11EdgeS002G032082P06LogY = N3.frac (-2503360775) (272374546169) := rfl
  have hInt2 : (272374546169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (272374546169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74187893400768712576561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2503360775 : Int) * (-2503360775 : Int) * (74187893400768712576561 : Int) = (6266815169808600625 : Int) * 272374546169 * 272374546169 := rfl
  have hBridge6 : (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogY) = N3.frac (6266815169808600625) (74187893400768712576561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P06LogY ^ 2) = (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogY) := pow_two q11EdgeS002G032082P06LogY
  have hBridge8 : (q11EdgeS002G032082P06LogY ^ 2) = N3.frac (6266815169808600625) (74187893400768712576561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P06LogH3 = N3.frac (544916310651150693131012076552905225926687892879) (3814163564379968572106022980828572994541604597653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P06LogH4 = N3.frac (816123228744984115747796) (7344601446676102545079539) := rfl
  have hInt19 : (74187893400768712576561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7344601446676102545079539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (544880509197138367443717568689796142077372085379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6266815169808600625 : Int) * (816123228744984115747796 : Int) * (544880509197138367443717568689796142077372085379 : Int) = (5114493430332241042072551872726264187972500 : Int) * 74187893400768712576561 * 7344601446676102545079539 := rfl
  have hBridge23 : ((q11EdgeS002G032082P06LogY ^ 2) * q11EdgeS002G032082P06LogH4) = N3.frac (5114493430332241042072551872726264187972500) (544880509197138367443717568689796142077372085379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (544880509197138367443717568689796142077372085379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3814163564379968572106022980828572994541604597653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 544880509197138367443717568689796142077372085379 + (5114493430332241042072551872726264187972500 : Int) * 7) * (3814163564379968572106022980828572994541604597653 : Int) = (544916310651150693131012076552905225926687892879 : Int) * 7 * 544880509197138367443717568689796142077372085379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G032082P06LogY ^ 2) * q11EdgeS002G032082P06LogH4)) = N3.frac (544916310651150693131012076552905225926687892879) (3814163564379968572106022980828572994541604597653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3814163564379968572106022980828572994541604597653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3814163564379968572106022980828572994541604597653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (544916310651150693131012076552905225926687892879 : Int) * 3814163564379968572106022980828572994541604597653 = (544916310651150693131012076552905225926687892879 : Int) * 3814163564379968572106022980828572994541604597653 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G032082P06LogY ^ 2) * q11EdgeS002G032082P06LogH4)) = q11EdgeS002G032082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P06LogY ^ 2) 3 2 q11EdgeS002G032082P06LogH4 q11EdgeS002G032082P06LogH3 q11EdgeS002G032082P06LogH4_exact hBridge32
theorem q11EdgeS002G032082P06LogH2_exact : hsum (q11EdgeS002G032082P06LogY ^ 2) 2 4 = q11EdgeS002G032082P06LogH2 := by
  have hBridge1 : q11EdgeS002G032082P06LogY = N3.frac (-2503360775) (272374546169) := rfl
  have hInt2 : (272374546169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (272374546169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74187893400768712576561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2503360775 : Int) * (-2503360775 : Int) * (74187893400768712576561 : Int) = (6266815169808600625 : Int) * 272374546169 * 272374546169 := rfl
  have hBridge6 : (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogY) = N3.frac (6266815169808600625) (74187893400768712576561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P06LogY ^ 2) = (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogY) := pow_two q11EdgeS002G032082P06LogY
  have hBridge8 : (q11EdgeS002G032082P06LogY ^ 2) = N3.frac (6266815169808600625) (74187893400768712576561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P06LogH2 = N3.frac (282981834376326464859253377169105736309194953442814958701152685825658208) (1414823799636585705118757298215701210164153768044567972247865606817056665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P06LogH3 = N3.frac (544916310651150693131012076552905225926687892879) (3814163564379968572106022980828572994541604597653) := rfl
  have hInt19 : (74187893400768712576561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3814163564379968572106022980828572994541604597653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (282964759927317141023751459643140242032830753608913594449573121363411333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6266815169808600625 : Int) * (544916310651150693131012076552905225926687892879 : Int) * (282964759927317141023751459643140242032830753608913594449573121363411333 : Int) = (3414889801864767100383505193098855272839966780272850315912892449375 : Int) * 74187893400768712576561 * 3814163564379968572106022980828572994541604597653 := rfl
  have hBridge23 : ((q11EdgeS002G032082P06LogY ^ 2) * q11EdgeS002G032082P06LogH3) = N3.frac (3414889801864767100383505193098855272839966780272850315912892449375) (282964759927317141023751459643140242032830753608913594449573121363411333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (282964759927317141023751459643140242032830753608913594449573121363411333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1414823799636585705118757298215701210164153768044567972247865606817056665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 282964759927317141023751459643140242032830753608913594449573121363411333 + (3414889801864767100383505193098855272839966780272850315912892449375 : Int) * 5) * (1414823799636585705118757298215701210164153768044567972247865606817056665 : Int) = (282981834376326464859253377169105736309194953442814958701152685825658208 : Int) * 5 * 282964759927317141023751459643140242032830753608913594449573121363411333 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G032082P06LogY ^ 2) * q11EdgeS002G032082P06LogH3)) = N3.frac (282981834376326464859253377169105736309194953442814958701152685825658208) (1414823799636585705118757298215701210164153768044567972247865606817056665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1414823799636585705118757298215701210164153768044567972247865606817056665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1414823799636585705118757298215701210164153768044567972247865606817056665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (282981834376326464859253377169105736309194953442814958701152685825658208 : Int) * 1414823799636585705118757298215701210164153768044567972247865606817056665 = (282981834376326464859253377169105736309194953442814958701152685825658208 : Int) * 1414823799636585705118757298215701210164153768044567972247865606817056665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G032082P06LogY ^ 2) * q11EdgeS002G032082P06LogH3)) = q11EdgeS002G032082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P06LogY ^ 2) 2 3 q11EdgeS002G032082P06LogH3 q11EdgeS002G032082P06LogH2 q11EdgeS002G032082P06LogH3_exact hBridge32
theorem q11EdgeS002G032082P06LogH1_exact : hsum (q11EdgeS002G032082P06LogY ^ 2) 1 5 = q11EdgeS002G032082P06LogH1 := by
  have hBridge1 : q11EdgeS002G032082P06LogY = N3.frac (-2503360775) (272374546169) := rfl
  have hInt2 : (272374546169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (272374546169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74187893400768712576561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2503360775 : Int) * (-2503360775 : Int) * (74187893400768712576561 : Int) = (6266815169808600625 : Int) * 272374546169 * 272374546169 := rfl
  have hBridge6 : (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogY) = N3.frac (6266815169808600625) (74187893400768712576561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P06LogY ^ 2) = (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogY) := pow_two q11EdgeS002G032082P06LogY
  have hBridge8 : (q11EdgeS002G032082P06LogY ^ 2) = N3.frac (6266815169808600625) (74187893400768712576561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P06LogH1 = N3.frac (6997874494191128090840700931270495577592259333334786714956273080233127757368036988944970891271) (20992559445661914375942532918664238495022210194021869515794909721739373815665741279022897565813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P06LogH2 = N3.frac (282981834376326464859253377169105736309194953442814958701152685825658208) (1414823799636585705118757298215701210164153768044567972247865606817056665) := rfl
  have hInt19 : (74187893400768712576561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1414823799636585705118757298215701210164153768044567972247865606817056665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20992559445661914375942532918664238495022210194021869515794909721739373815665741279022897565813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6266815169808600625 : Int) * (282981834376326464859253377169105736309194953442814958701152685825658208 : Int) * (20992559445661914375942532918664238495022210194021869515794909721739373815665741279022897565813 : Int) = (354678970489965526523291715749412584855935327496876357969839653336485479456562604005036000 : Int) * 74187893400768712576561 * 1414823799636585705118757298215701210164153768044567972247865606817056665 := rfl
  have hBridge23 : ((q11EdgeS002G032082P06LogY ^ 2) * q11EdgeS002G032082P06LogH2) = N3.frac (354678970489965526523291715749412584855935327496876357969839653336485479456562604005036000) (20992559445661914375942532918664238495022210194021869515794909721739373815665741279022897565813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20992559445661914375942532918664238495022210194021869515794909721739373815665741279022897565813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20992559445661914375942532918664238495022210194021869515794909721739373815665741279022897565813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20992559445661914375942532918664238495022210194021869515794909721739373815665741279022897565813 + (354678970489965526523291715749412584855935327496876357969839653336485479456562604005036000 : Int) * 3) * (20992559445661914375942532918664238495022210194021869515794909721739373815665741279022897565813 : Int) = (6997874494191128090840700931270495577592259333334786714956273080233127757368036988944970891271 : Int) * 3 * 20992559445661914375942532918664238495022210194021869515794909721739373815665741279022897565813 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G032082P06LogY ^ 2) * q11EdgeS002G032082P06LogH2)) = N3.frac (6997874494191128090840700931270495577592259333334786714956273080233127757368036988944970891271) (20992559445661914375942532918664238495022210194021869515794909721739373815665741279022897565813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20992559445661914375942532918664238495022210194021869515794909721739373815665741279022897565813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20992559445661914375942532918664238495022210194021869515794909721739373815665741279022897565813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6997874494191128090840700931270495577592259333334786714956273080233127757368036988944970891271 : Int) * 20992559445661914375942532918664238495022210194021869515794909721739373815665741279022897565813 = (6997874494191128090840700931270495577592259333334786714956273080233127757368036988944970891271 : Int) * 20992559445661914375942532918664238495022210194021869515794909721739373815665741279022897565813 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G032082P06LogY ^ 2) * q11EdgeS002G032082P06LogH2)) = q11EdgeS002G032082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P06LogY ^ 2) 1 4 q11EdgeS002G032082P06LogH2 q11EdgeS002G032082P06LogH1 q11EdgeS002G032082P06LogH2_exact hBridge32
theorem q11EdgeS002G032082P06LogH0_exact : hsum (q11EdgeS002G032082P06LogY ^ 2) 0 6 = q11EdgeS002G032082P06LogH0 := by
  have hBridge1 : q11EdgeS002G032082P06LogY = N3.frac (-2503360775) (272374546169) := rfl
  have hInt2 : (272374546169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (272374546169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74187893400768712576561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2503360775 : Int) * (-2503360775 : Int) * (74187893400768712576561 : Int) = (6266815169808600625 : Int) * 272374546169 * 272374546169 := rfl
  have hBridge6 : (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogY) = N3.frac (6266815169808600625) (74187893400768712576561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P06LogY ^ 2) = (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogY) := pow_two q11EdgeS002G032082P06LogY
  have hBridge8 : (q11EdgeS002G032082P06LogY ^ 2) = N3.frac (6266815169808600625) (74187893400768712576561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P06LogH0 = N3.frac (1557437616750103054272031461789494333949335372718500522183302613976876040415954461788461916687742000116575173836353468) (1557393762364066440622436884769891946733659106726445297077669849733693173757607925640493530615790035542532086298709093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P06LogH1 = N3.frac (6997874494191128090840700931270495577592259333334786714956273080233127757368036988944970891271) (20992559445661914375942532918664238495022210194021869515794909721739373815665741279022897565813) := rfl
  have hInt19 : (74187893400768712576561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20992559445661914375942532918664238495022210194021869515794909721739373815665741279022897565813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1557393762364066440622436884769891946733659106726445297077669849733693173757607925640493530615790035542532086298709093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6266815169808600625 : Int) * (6997874494191128090840700931270495577592259333334786714956273080233127757368036988944970891271 : Int) * (1557393762364066440622436884769891946733659106726445297077669849733693173757607925640493530615790035542532086298709093 : Int) = (43854386036613649594577019602387215676265992055225105632764243182866658346536147968386071951964574043087537644375 : Int) * 74187893400768712576561 * 20992559445661914375942532918664238495022210194021869515794909721739373815665741279022897565813 := rfl
  have hBridge23 : ((q11EdgeS002G032082P06LogY ^ 2) * q11EdgeS002G032082P06LogH1) = N3.frac (43854386036613649594577019602387215676265992055225105632764243182866658346536147968386071951964574043087537644375) (1557393762364066440622436884769891946733659106726445297077669849733693173757607925640493530615790035542532086298709093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1557393762364066440622436884769891946733659106726445297077669849733693173757607925640493530615790035542532086298709093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1557393762364066440622436884769891946733659106726445297077669849733693173757607925640493530615790035542532086298709093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1557393762364066440622436884769891946733659106726445297077669849733693173757607925640493530615790035542532086298709093 + (43854386036613649594577019602387215676265992055225105632764243182866658346536147968386071951964574043087537644375 : Int) * 1) * (1557393762364066440622436884769891946733659106726445297077669849733693173757607925640493530615790035542532086298709093 : Int) = (1557437616750103054272031461789494333949335372718500522183302613976876040415954461788461916687742000116575173836353468 : Int) * 1 * 1557393762364066440622436884769891946733659106726445297077669849733693173757607925640493530615790035542532086298709093 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G032082P06LogY ^ 2) * q11EdgeS002G032082P06LogH1)) = N3.frac (1557437616750103054272031461789494333949335372718500522183302613976876040415954461788461916687742000116575173836353468) (1557393762364066440622436884769891946733659106726445297077669849733693173757607925640493530615790035542532086298709093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1557393762364066440622436884769891946733659106726445297077669849733693173757607925640493530615790035542532086298709093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1557393762364066440622436884769891946733659106726445297077669849733693173757607925640493530615790035542532086298709093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1557437616750103054272031461789494333949335372718500522183302613976876040415954461788461916687742000116575173836353468 : Int) * 1557393762364066440622436884769891946733659106726445297077669849733693173757607925640493530615790035542532086298709093 = (1557437616750103054272031461789494333949335372718500522183302613976876040415954461788461916687742000116575173836353468 : Int) * 1557393762364066440622436884769891946733659106726445297077669849733693173757607925640493530615790035542532086298709093 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G032082P06LogY ^ 2) * q11EdgeS002G032082P06LogH1)) = q11EdgeS002G032082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P06LogY ^ 2) 0 5 q11EdgeS002G032082P06LogH1 q11EdgeS002G032082P06LogH0 q11EdgeS002G032082P06LogH1_exact hBridge32
theorem q11EdgeS002G032082P06LogP0_exact : (q11EdgeS002G032082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G032082P06LogP0 := by
  have hBridge1 : q11EdgeS002G032082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G032082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G032082P06LogP1_exact : (q11EdgeS002G032082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G032082P06LogP1 := by
  have hBridge1 : q11EdgeS002G032082P06LogP1 = N3.frac (6266815169808600625) (74187893400768712576561) := rfl
  have hBridge2 : q11EdgeS002G032082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G032082P06LogY = N3.frac (-2503360775) (272374546169) := rfl
  have hInt4 : (272374546169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272374546169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74187893400768712576561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2503360775 : Int) * (-2503360775 : Int) * (74187893400768712576561 : Int) = (6266815169808600625 : Int) * 272374546169 * 272374546169 := rfl
  have hBridge8 : (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogY) = N3.frac (6266815169808600625) (74187893400768712576561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P06LogY ^ 2) = (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogY) := pow_two q11EdgeS002G032082P06LogY
  have hBridge10 : (q11EdgeS002G032082P06LogY ^ 2) = N3.frac (6266815169808600625) (74187893400768712576561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74187893400768712576561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (74187893400768712576561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6266815169808600625 : Int) * (74187893400768712576561 : Int) = (6266815169808600625 : Int) * 1 * 74187893400768712576561 := rfl
  have hBridge15 : (q11EdgeS002G032082P06LogP0 * (q11EdgeS002G032082P06LogY ^ 2)) = N3.frac (6266815169808600625) (74187893400768712576561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (74187893400768712576561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (74187893400768712576561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6266815169808600625 : Int) * 74187893400768712576561 = (6266815169808600625 : Int) * 74187893400768712576561 := rfl
  have hBridge19 : (q11EdgeS002G032082P06LogP0 * (q11EdgeS002G032082P06LogY ^ 2)) = q11EdgeS002G032082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P06LogY ^ 2) 0 q11EdgeS002G032082P06LogP0 q11EdgeS002G032082P06LogP1 q11EdgeS002G032082P06LogP0_exact hBridge19
theorem q11EdgeS002G032082P06LogP2_exact : (q11EdgeS002G032082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G032082P06LogP2 := by
  have hBridge1 : q11EdgeS002G032082P06LogP2 = N3.frac (39272972372543199886479596220750390625) (5503843527243821893370884532220163051286586721) := rfl
  have hBridge2 : q11EdgeS002G032082P06LogP1 = N3.frac (6266815169808600625) (74187893400768712576561) := rfl
  have hBridge3 : q11EdgeS002G032082P06LogY = N3.frac (-2503360775) (272374546169) := rfl
  have hInt4 : (272374546169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272374546169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74187893400768712576561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2503360775 : Int) * (-2503360775 : Int) * (74187893400768712576561 : Int) = (6266815169808600625 : Int) * 272374546169 * 272374546169 := rfl
  have hBridge8 : (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogY) = N3.frac (6266815169808600625) (74187893400768712576561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P06LogY ^ 2) = (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogY) := pow_two q11EdgeS002G032082P06LogY
  have hBridge10 : (q11EdgeS002G032082P06LogY ^ 2) = N3.frac (6266815169808600625) (74187893400768712576561) := hBridge9.trans hBridge8
  have hInt11 : (74187893400768712576561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74187893400768712576561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5503843527243821893370884532220163051286586721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6266815169808600625 : Int) * (6266815169808600625 : Int) * (5503843527243821893370884532220163051286586721 : Int) = (39272972372543199886479596220750390625 : Int) * 74187893400768712576561 * 74187893400768712576561 := rfl
  have hBridge15 : (q11EdgeS002G032082P06LogP1 * (q11EdgeS002G032082P06LogY ^ 2)) = N3.frac (39272972372543199886479596220750390625) (5503843527243821893370884532220163051286586721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5503843527243821893370884532220163051286586721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5503843527243821893370884532220163051286586721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39272972372543199886479596220750390625 : Int) * 5503843527243821893370884532220163051286586721 = (39272972372543199886479596220750390625 : Int) * 5503843527243821893370884532220163051286586721 := rfl
  have hBridge19 : (q11EdgeS002G032082P06LogP1 * (q11EdgeS002G032082P06LogY ^ 2)) = q11EdgeS002G032082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P06LogY ^ 2) 1 q11EdgeS002G032082P06LogP1 q11EdgeS002G032082P06LogP2 q11EdgeS002G032082P06LogP1_exact hBridge19
theorem q11EdgeS002G032082P06LogP3_exact : (q11EdgeS002G032082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G032082P06LogP3 := by
  have hBridge1 : q11EdgeS002G032082P06LogP3 = N3.frac (246116459027727794162435575872900951085271794453369140625) (408318556893675528172801529066580435833810611268273585064319078446481) := rfl
  have hBridge2 : q11EdgeS002G032082P06LogP2 = N3.frac (39272972372543199886479596220750390625) (5503843527243821893370884532220163051286586721) := rfl
  have hBridge3 : q11EdgeS002G032082P06LogY = N3.frac (-2503360775) (272374546169) := rfl
  have hInt4 : (272374546169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272374546169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74187893400768712576561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2503360775 : Int) * (-2503360775 : Int) * (74187893400768712576561 : Int) = (6266815169808600625 : Int) * 272374546169 * 272374546169 := rfl
  have hBridge8 : (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogY) = N3.frac (6266815169808600625) (74187893400768712576561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P06LogY ^ 2) = (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogY) := pow_two q11EdgeS002G032082P06LogY
  have hBridge10 : (q11EdgeS002G032082P06LogY ^ 2) = N3.frac (6266815169808600625) (74187893400768712576561) := hBridge9.trans hBridge8
  have hInt11 : (5503843527243821893370884532220163051286586721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74187893400768712576561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (408318556893675528172801529066580435833810611268273585064319078446481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39272972372543199886479596220750390625 : Int) * (6266815169808600625 : Int) * (408318556893675528172801529066580435833810611268273585064319078446481 : Int) = (246116459027727794162435575872900951085271794453369140625 : Int) * 5503843527243821893370884532220163051286586721 * 74187893400768712576561 := rfl
  have hBridge15 : (q11EdgeS002G032082P06LogP2 * (q11EdgeS002G032082P06LogY ^ 2)) = N3.frac (246116459027727794162435575872900951085271794453369140625) (408318556893675528172801529066580435833810611268273585064319078446481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (408318556893675528172801529066580435833810611268273585064319078446481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (408318556893675528172801529066580435833810611268273585064319078446481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246116459027727794162435575872900951085271794453369140625 : Int) * 408318556893675528172801529066580435833810611268273585064319078446481 = (246116459027727794162435575872900951085271794453369140625 : Int) * 408318556893675528172801529066580435833810611268273585064319078446481 := rfl
  have hBridge19 : (q11EdgeS002G032082P06LogP2 * (q11EdgeS002G032082P06LogY ^ 2)) = q11EdgeS002G032082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P06LogY ^ 2) 2 q11EdgeS002G032082P06LogP2 q11EdgeS002G032082P06LogP3 q11EdgeS002G032082P06LogP2_exact hBridge19
theorem q11EdgeS002G032082P06LogP4_exact : (q11EdgeS002G032082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G032082P06LogP4 := by
  have hBridge1 : q11EdgeS002G032082P06LogP4 = N3.frac (1542366358974541454652668503555162854468770923578868994915109961090087890625) (30292293572383714828199903201535697684014733324706882418174472902942819358825023490653531841) := rfl
  have hBridge2 : q11EdgeS002G032082P06LogP3 = N3.frac (246116459027727794162435575872900951085271794453369140625) (408318556893675528172801529066580435833810611268273585064319078446481) := rfl
  have hBridge3 : q11EdgeS002G032082P06LogY = N3.frac (-2503360775) (272374546169) := rfl
  have hInt4 : (272374546169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272374546169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74187893400768712576561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2503360775 : Int) * (-2503360775 : Int) * (74187893400768712576561 : Int) = (6266815169808600625 : Int) * 272374546169 * 272374546169 := rfl
  have hBridge8 : (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogY) = N3.frac (6266815169808600625) (74187893400768712576561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P06LogY ^ 2) = (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogY) := pow_two q11EdgeS002G032082P06LogY
  have hBridge10 : (q11EdgeS002G032082P06LogY ^ 2) = N3.frac (6266815169808600625) (74187893400768712576561) := hBridge9.trans hBridge8
  have hInt11 : (408318556893675528172801529066580435833810611268273585064319078446481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74187893400768712576561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30292293572383714828199903201535697684014733324706882418174472902942819358825023490653531841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (246116459027727794162435575872900951085271794453369140625 : Int) * (6266815169808600625 : Int) * (30292293572383714828199903201535697684014733324706882418174472902942819358825023490653531841 : Int) = (1542366358974541454652668503555162854468770923578868994915109961090087890625 : Int) * 408318556893675528172801529066580435833810611268273585064319078446481 * 74187893400768712576561 := rfl
  have hBridge15 : (q11EdgeS002G032082P06LogP3 * (q11EdgeS002G032082P06LogY ^ 2)) = N3.frac (1542366358974541454652668503555162854468770923578868994915109961090087890625) (30292293572383714828199903201535697684014733324706882418174472902942819358825023490653531841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30292293572383714828199903201535697684014733324706882418174472902942819358825023490653531841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30292293572383714828199903201535697684014733324706882418174472902942819358825023490653531841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1542366358974541454652668503555162854468770923578868994915109961090087890625 : Int) * 30292293572383714828199903201535697684014733324706882418174472902942819358825023490653531841 = (1542366358974541454652668503555162854468770923578868994915109961090087890625 : Int) * 30292293572383714828199903201535697684014733324706882418174472902942819358825023490653531841 := rfl
  have hBridge19 : (q11EdgeS002G032082P06LogP3 * (q11EdgeS002G032082P06LogY ^ 2)) = q11EdgeS002G032082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P06LogY ^ 2) 3 q11EdgeS002G032082P06LogP3 q11EdgeS002G032082P06LogP4 q11EdgeS002G032082P06LogP3_exact hBridge19
theorem q11EdgeS002G032082P06LogP5_exact : (q11EdgeS002G032082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G032082P06LogP5 := by
  have hBridge1 : q11EdgeS002G032082P06LogP5 = N3.frac (9665724895824114074682457183728581914542752466770428196985495677543842304993133640289306640625) (2247321446412794286612463037185991265127935218941479505162582755748474998207226443925676090354675375963249763778801) := rfl
  have hBridge2 : q11EdgeS002G032082P06LogP4 = N3.frac (1542366358974541454652668503555162854468770923578868994915109961090087890625) (30292293572383714828199903201535697684014733324706882418174472902942819358825023490653531841) := rfl
  have hBridge3 : q11EdgeS002G032082P06LogY = N3.frac (-2503360775) (272374546169) := rfl
  have hInt4 : (272374546169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272374546169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74187893400768712576561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2503360775 : Int) * (-2503360775 : Int) * (74187893400768712576561 : Int) = (6266815169808600625 : Int) * 272374546169 * 272374546169 := rfl
  have hBridge8 : (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogY) = N3.frac (6266815169808600625) (74187893400768712576561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P06LogY ^ 2) = (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogY) := pow_two q11EdgeS002G032082P06LogY
  have hBridge10 : (q11EdgeS002G032082P06LogY ^ 2) = N3.frac (6266815169808600625) (74187893400768712576561) := hBridge9.trans hBridge8
  have hInt11 : (30292293572383714828199903201535697684014733324706882418174472902942819358825023490653531841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74187893400768712576561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2247321446412794286612463037185991265127935218941479505162582755748474998207226443925676090354675375963249763778801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1542366358974541454652668503555162854468770923578868994915109961090087890625 : Int) * (6266815169808600625 : Int) * (2247321446412794286612463037185991265127935218941479505162582755748474998207226443925676090354675375963249763778801 : Int) = (9665724895824114074682457183728581914542752466770428196985495677543842304993133640289306640625 : Int) * 30292293572383714828199903201535697684014733324706882418174472902942819358825023490653531841 * 74187893400768712576561 := rfl
  have hBridge15 : (q11EdgeS002G032082P06LogP4 * (q11EdgeS002G032082P06LogY ^ 2)) = N3.frac (9665724895824114074682457183728581914542752466770428196985495677543842304993133640289306640625) (2247321446412794286612463037185991265127935218941479505162582755748474998207226443925676090354675375963249763778801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2247321446412794286612463037185991265127935218941479505162582755748474998207226443925676090354675375963249763778801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2247321446412794286612463037185991265127935218941479505162582755748474998207226443925676090354675375963249763778801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9665724895824114074682457183728581914542752466770428196985495677543842304993133640289306640625 : Int) * 2247321446412794286612463037185991265127935218941479505162582755748474998207226443925676090354675375963249763778801 = (9665724895824114074682457183728581914542752466770428196985495677543842304993133640289306640625 : Int) * 2247321446412794286612463037185991265127935218941479505162582755748474998207226443925676090354675375963249763778801 := rfl
  have hBridge19 : (q11EdgeS002G032082P06LogP4 * (q11EdgeS002G032082P06LogY ^ 2)) = q11EdgeS002G032082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P06LogY ^ 2) 4 q11EdgeS002G032082P06LogP4 q11EdgeS002G032082P06LogP5 q11EdgeS002G032082P06LogP4_exact hBridge19
theorem q11EdgeS002G032082P06LogP6_exact : (q11EdgeS002G032082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G032082P06LogP6 := by
  have hBridge1 : q11EdgeS002G032082P06LogP6 = N3.frac (60573311404347214031047860068042828676214254024232054099344884356615778540271643690528104886207640171051025390625) (166724043903733739190767227301052082320452014285327477518736839513637004670943704481537502209681105038566951341386320860974576728381283361) := rfl
  have hBridge2 : q11EdgeS002G032082P06LogP5 = N3.frac (9665724895824114074682457183728581914542752466770428196985495677543842304993133640289306640625) (2247321446412794286612463037185991265127935218941479505162582755748474998207226443925676090354675375963249763778801) := rfl
  have hBridge3 : q11EdgeS002G032082P06LogY = N3.frac (-2503360775) (272374546169) := rfl
  have hInt4 : (272374546169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272374546169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74187893400768712576561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2503360775 : Int) * (-2503360775 : Int) * (74187893400768712576561 : Int) = (6266815169808600625 : Int) * 272374546169 * 272374546169 := rfl
  have hBridge8 : (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogY) = N3.frac (6266815169808600625) (74187893400768712576561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P06LogY ^ 2) = (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogY) := pow_two q11EdgeS002G032082P06LogY
  have hBridge10 : (q11EdgeS002G032082P06LogY ^ 2) = N3.frac (6266815169808600625) (74187893400768712576561) := hBridge9.trans hBridge8
  have hInt11 : (2247321446412794286612463037185991265127935218941479505162582755748474998207226443925676090354675375963249763778801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74187893400768712576561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (166724043903733739190767227301052082320452014285327477518736839513637004670943704481537502209681105038566951341386320860974576728381283361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9665724895824114074682457183728581914542752466770428196985495677543842304993133640289306640625 : Int) * (6266815169808600625 : Int) * (166724043903733739190767227301052082320452014285327477518736839513637004670943704481537502209681105038566951341386320860974576728381283361 : Int) = (60573311404347214031047860068042828676214254024232054099344884356615778540271643690528104886207640171051025390625 : Int) * 2247321446412794286612463037185991265127935218941479505162582755748474998207226443925676090354675375963249763778801 * 74187893400768712576561 := rfl
  have hBridge15 : (q11EdgeS002G032082P06LogP5 * (q11EdgeS002G032082P06LogY ^ 2)) = N3.frac (60573311404347214031047860068042828676214254024232054099344884356615778540271643690528104886207640171051025390625) (166724043903733739190767227301052082320452014285327477518736839513637004670943704481537502209681105038566951341386320860974576728381283361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (166724043903733739190767227301052082320452014285327477518736839513637004670943704481537502209681105038566951341386320860974576728381283361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (166724043903733739190767227301052082320452014285327477518736839513637004670943704481537502209681105038566951341386320860974576728381283361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60573311404347214031047860068042828676214254024232054099344884356615778540271643690528104886207640171051025390625 : Int) * 166724043903733739190767227301052082320452014285327477518736839513637004670943704481537502209681105038566951341386320860974576728381283361 = (60573311404347214031047860068042828676214254024232054099344884356615778540271643690528104886207640171051025390625 : Int) * 166724043903733739190767227301052082320452014285327477518736839513637004670943704481537502209681105038566951341386320860974576728381283361 := rfl
  have hBridge19 : (q11EdgeS002G032082P06LogP5 * (q11EdgeS002G032082P06LogY ^ 2)) = q11EdgeS002G032082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P06LogY ^ 2) 5 q11EdgeS002G032082P06LogP5 q11EdgeS002G032082P06LogP6 q11EdgeS002G032082P06LogP5_exact hBridge19
def q11EdgeS002G032082P06LogPositive : QI := ⟨((370955932417 : Rat) / 549755813888), ((185477966209 : Rat) / 274877906944)⟩
theorem q11EdgeS002G032082P06LogPositive_exact : logPos q11EdgeS002G032082P06LogArgument q11EdgeS002G032082P06LogK = q11EdgeS002G032082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G032082P06LogArgument q11EdgeS002G032082P06LogK q11EdgeS002G032082P06LogDown q11EdgeS002G032082P06LogUp q11EdgeS002G032082P06LogY q11EdgeS002G032082P06LogH0 q11EdgeS002G032082P06LogP6 q11EdgeS002G032082P06LogPositive
    q11EdgeS002G032082P06LogDown_exact q11EdgeS002G032082P06LogUp_exact q11EdgeS002G032082P06LogY_exact q11EdgeS002G032082P06LogH0_exact q11EdgeS002G032082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P06LogDown = N3.frac (134935592697) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G032082P06LogUp = N3.frac (1079484741577) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G032082P06LogY = N3.frac (-2503360775) (272374546169) := rfl
  have hBridge7 : q11EdgeS002G032082P06LogH0 = N3.frac (1557437616750103054272031461789494333949335372718500522183302613976876040415954461788461916687742000116575173836353468) (1557393762364066440622436884769891946733659106726445297077669849733693173757607925640493530615790035542532086298709093) := rfl
  have hBridge8 : q11EdgeS002G032082P06LogP6 = N3.frac (60573311404347214031047860068042828676214254024232054099344884356615778540271643690528104886207640171051025390625) (166724043903733739190767227301052082320452014285327477518736839513637004670943704481537502209681105038566951341386320860974576728381283361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (134935592697 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134935592696 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G032082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (272374546169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272374546168 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-2503360775 : Int) * 1 < (0 : Int) * 272374546169 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2503360774 rfl
  have hBridge16 : q11EdgeS002G032082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G032082P06LogY) = N3.frac (2503360775) (272374546169) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-2503360775) (272374546169))
  have hInt18 : (272374546169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1557393762364066440622436884769891946733659106726445297077669849733693173757607925640493530615790035542532086298709093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (424194419230344029317899432368045466986748321111369473022134707265229103710521719157366924050656318036289556702731632176428614717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-2503360775 : Int) * (1557437616750103054272031461789494333949335372718500522183302613976876040415954461788461916687742000116575173836353468 : Int) * (424194419230344029317899432368045466986748321111369473022134707265229103710521719157366924050656318036289556702731632176428614717 : Int) = (-3898828239281690963272299741009731422693517009383499324050697123784678236614615083827471909817411246411879717520733540826417700 : Int) * 272374546169 * 1557393762364066440622436884769891946733659106726445297077669849733693173757607925640493530615790035542532086298709093 := rfl
  have hBridge22 : (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogH0) = N3.frac (-3898828239281690963272299741009731422693517009383499324050697123784678236614615083827471909817411246411879717520733540826417700) (424194419230344029317899432368045466986748321111369473022134707265229103710521719157366924050656318036289556702731632176428614717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (424194419230344029317899432368045466986748321111369473022134707265229103710521719157366924050656318036289556702731632176428614717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (424194419230344029317899432368045466986748321111369473022134707265229103710521719157366924050656318036289556702731632176428614717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3898828239281690963272299741009731422693517009383499324050697123784678236614615083827471909817411246411879717520733540826417700 : Int) * (424194419230344029317899432368045466986748321111369473022134707265229103710521719157366924050656318036289556702731632176428614717 : Int) = (-7797656478563381926544599482019462845387034018766998648101394247569356473229230167654943819634822492823759435041467081652835400 : Int) * 1 * 424194419230344029317899432368045466986748321111369473022134707265229103710521719157366924050656318036289556702731632176428614717 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogH0)) = N3.frac (-7797656478563381926544599482019462845387034018766998648101394247569356473229230167654943819634822492823759435041467081652835400) (424194419230344029317899432368045466986748321111369473022134707265229103710521719157366924050656318036289556702731632176428614717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (272374546169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (166724043903733739190767227301052082320452014285327477518736839513637004670943704481537502209681105038566951341386320860974576728381283361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45411385793739908336698632851042527658265545817907976564711496856668265833852824689106428603715725663094092613732004931812567679439720837446165994009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2503360775 : Int) * (60573311404347214031047860068042828676214254024232054099344884356615778540271643690528104886207640171051025390625 : Int) * (45411385793739908336698632851042527658265545817907976564711496856668265833852824689106428603715725663094092613732004931812567679439720837446165994009 : Int) = (151636851781502980085854845042027248328079939020148423729977936695263051743802790659644296807218044909523427486419677734375 : Int) * 272374546169 * 166724043903733739190767227301052082320452014285327477518736839513637004670943704481537502209681105038566951341386320860974576728381283361 := rfl
  have hBridge32 : ((-q11EdgeS002G032082P06LogY) * q11EdgeS002G032082P06LogP6) = N3.frac (151636851781502980085854845042027248328079939020148423729977936695263051743802790659644296807218044909523427486419677734375) (45411385793739908336698632851042527658265545817907976564711496856668265833852824689106428603715725663094092613732004931812567679439720837446165994009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (272374546169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (272374546169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (74187893400768712576561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-2503360775 : Int) * (-2503360775 : Int) * (74187893400768712576561 : Int) = (6266815169808600625 : Int) * 272374546169 * 272374546169 := rfl
  have hBridge37 : (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogY) = N3.frac (6266815169808600625) (74187893400768712576561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G032082P06LogY ^ 2) = (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogY) := pow_two q11EdgeS002G032082P06LogY
  have hBridge39 : (q11EdgeS002G032082P06LogY ^ 2) = N3.frac (6266815169808600625) (74187893400768712576561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (74187893400768712576561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (74187893400768712576561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 74187893400768712576561 - (6266815169808600625 : Int) * 1) * (74187893400768712576561 : Int) = (74181626585598903975936 : Int) * 1 * 74187893400768712576561 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G032082P06LogY ^ 2)) = N3.frac (74181626585598903975936) (74187893400768712576561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (45411385793739908336698632851042527658265545817907976564711496856668265833852824689106428603715725663094092613732004931812567679439720837446165994009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (74187893400768712576561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (45407549793709055711676224249185309723592971229314383614190476648722028126758276019570284501812513187904457410388793810998007545148322161356265488384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (74181626585598903975936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (151636851781502980085854845042027248328079939020148423729977936695263051743802790659644296807218044909523427486419677734375 : Int) * 74187893400768712576561 * (45407549793709055711676224249185309723592971229314383614190476648722028126758276019570284501812513187904457410388793810998007545148322161356265488384 : Int) = (151636851781502980085854845042027248328079939020148423729977936695263051743802790659644296807218044909523427486419677734375 : Int) * 45411385793739908336698632851042527658265545817907976564711496856668265833852824689106428603715725663094092613732004931812567679439720837446165994009 * (74181626585598903975936 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G032082P06LogY) * q11EdgeS002G032082P06LogP6) / ((1 : Rat) - (q11EdgeS002G032082P06LogY ^ 2))) = N3.frac (151636851781502980085854845042027248328079939020148423729977936695263051743802790659644296807218044909523427486419677734375) (45407549793709055711676224249185309723592971229314383614190476648722028126758276019570284501812513187904457410388793810998007545148322161356265488384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (45407549793709055711676224249185309723592971229314383614190476648722028126758276019570284501812513187904457410388793810998007545148322161356265488384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (22703774896854527855838112124592654861796485614657191807095238324361014063379138009785142250906256593952228705194396905499003772574161080678132744192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (151636851781502980085854845042027248328079939020148423729977936695263051743802790659644296807218044909523427486419677734375 : Int) * (22703774896854527855838112124592654861796485614657191807095238324361014063379138009785142250906256593952228705194396905499003772574161080678132744192 : Int) = (151636851781502980085854845042027248328079939020148423729977936695263051743802790659644296807218044909523427486419677734375 : Int) * 1 * 45407549793709055711676224249185309723592971229314383614190476648722028126758276019570284501812513187904457410388793810998007545148322161356265488384 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G032082P06LogY) * q11EdgeS002G032082P06LogP6) / ((1 : Rat) - (q11EdgeS002G032082P06LogY ^ 2)))) = N3.frac (151636851781502980085854845042027248328079939020148423729977936695263051743802790659644296807218044909523427486419677734375) (22703774896854527855838112124592654861796485614657191807095238324361014063379138009785142250906256593952228705194396905499003772574161080678132744192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G032082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G032082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G032082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G032082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1079484741577 : Int) * 137438953472 - (134935592697 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS002G032082P06LogUp - q11EdgeS002G032082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079484741576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (134935592697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (1079484741576 : Int) = (1 : Int) * 1099511627776 * (134935592697 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G032082P06LogUp - q11EdgeS002G032082P06LogDown) / q11EdgeS002G032082P06LogDown) = N3.frac (1) (1079484741576) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (424194419230344029317899432368045466986748321111369473022134707265229103710521719157366924050656318036289556702731632176428614717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (22703774896854527855838112124592654861796485614657191807095238324361014063379138009785142250906256593952228705194396905499003772574161080678132744192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (582730222352599548299844877864544808119443130776201256382111116991932694293397875584485317773260585911440536766656187241141096829403467737405407100928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7797656478563381926544599482019462845387034018766998648101394247569356473229230167654943819634822492823759435041467081652835400 : Int) * 22703774896854527855838112124592654861796485614657191807095238324361014063379138009785142250906256593952228705194396905499003772574161080678132744192 - (151636851781502980085854845042027248328079939020148423729977936695263051743802790659644296807218044909523427486419677734375 : Int) * 424194419230344029317899432368045466986748321111369473022134707265229103710521719157366924050656318036289556702731632176428614717) * (582730222352599548299844877864544808119443130776201256382111116991932694293397875584485317773260585911440536766656187241141096829403467737405407100928 : Int) = (-10711904465473424125882672342248422736846723866968850488796401369270110919705424404613891331193235775092311565697440781468957640832813908466316829225 : Int) * 424194419230344029317899432368045466986748321111369473022134707265229103710521719157366924050656318036289556702731632176428614717 * 22703774896854527855838112124592654861796485614657191807095238324361014063379138009785142250906256593952228705194396905499003772574161080678132744192 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082P06LogY) * q11EdgeS002G032082P06LogP6) / ((1 : Rat) - (q11EdgeS002G032082P06LogY ^ 2))))) = N3.frac (-10711904465473424125882672342248422736846723866968850488796401369270110919705424404613891331193235775092311565697440781468957640832813908466316829225) (582730222352599548299844877864544808119443130776201256382111116991932694293397875584485317773260585911440536766656187241141096829403467737405407100928) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G032082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (582730222352599548299844877864544808119443130776201256382111116991932694293397875584485317773260585911440536766656187241141096829403467737405407100928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (277867423225688718938753546650192646083566251171208027068191107269255015513132989685290011297827046352119701751068204517908619322492345684721664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-10711904465473424125882672342248422736846723866968850488796401369270110919705424404613891331193235775092311565697440781468957640832813908466316829225 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 582730222352599548299844877864544808119443130776201256382111116991932694293397875584485317773260585911440536766656187241141096829403467737405407100928) * (277867423225688718938753546650192646083566251171208027068191107269255015513132989685290011297827046352119701751068204517908619322492345684721664000000000000000000000 : Int) = (187495186894083487085958558527973322593570471857656831379478516438047158368725130307063151387782726163774678449129531743184011984717073389164115917820675929516781763 : Int) * 582730222352599548299844877864544808119443130776201256382111116991932694293397875584485317773260585911440536766656187241141096829403467737405407100928 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082P06LogY) * q11EdgeS002G032082P06LogP6) / ((1 : Rat) - (q11EdgeS002G032082P06LogY ^ 2))))) + ((q11EdgeS002G032082P06LogK : Rat) * L2.lo)) = N3.frac (187495186894083487085958558527973322593570471857656831379478516438047158368725130307063151387782726163774678449129531743184011984717073389164115917820675929516781763) (277867423225688718938753546650192646083566251171208027068191107269255015513132989685290011297827046352119701751068204517908619322492345684721664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (424194419230344029317899432368045466986748321111369473022134707265229103710521719157366924050656318036289556702731632176428614717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (22703774896854527855838112124592654861796485614657191807095238324361014063379138009785142250906256593952228705194396905499003772574161080678132744192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1748190667057798644899534633593634424358329392328603769146333350975798082880193626753455953319781757734321610299968561723423290488210403212216221302784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7797656478563381926544599482019462845387034018766998648101394247569356473229230167654943819634822492823759435041467081652835400 : Int) * 22703774896854527855838112124592654861796485614657191807095238324361014063379138009785142250906256593952228705194396905499003772574161080678132744192 + (151636851781502980085854845042027248328079939020148423729977936695263051743802790659644296807218044909523427486419677734375 : Int) * 424194419230344029317899432368045466986748321111369473022134707265229103710521719157366924050656318036289556702731632176428614717) * (1748190667057798644899534633593634424358329392328603769146333350975798082880193626753455953319781757734321610299968561723423290488210403212216221302784 : Int) = (-32135713396420272377647993674670093859081238379260414994192961583499723656259018797239422923069738779647173111870614032827956855890608816768579393925 : Int) * 424194419230344029317899432368045466986748321111369473022134707265229103710521719157366924050656318036289556702731632176428614717 * 22703774896854527855838112124592654861796485614657191807095238324361014063379138009785142250906256593952228705194396905499003772574161080678132744192 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082P06LogY) * q11EdgeS002G032082P06LogP6) / ((1 : Rat) - (q11EdgeS002G032082P06LogY ^ 2))))) = N3.frac (-32135713396420272377647993674670093859081238379260414994192961583499723656259018797239422923069738779647173111870614032827956855890608816768579393925) (1748190667057798644899534633593634424358329392328603769146333350975798082880193626753455953319781757734321610299968561723423290488210403212216221302784) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1748190667057798644899534633593634424358329392328603769146333350975798082880193626753455953319781757734321610299968561723423290488210403212216221302784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1079484741576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1748190667057798644899534633593634424358329392328603769146333350975798082880193626753455953319781757734321610299968561723423290488210403212216221302784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-32135713396420272377647993674670093859081238379260414994192961583499723656259018797239422923069738779647173111870614032827956855890608816768579393925 : Int) * 1079484741576 + (1 : Int) * 1748190667057798644899534633593634424358329392328603769146333350975798082880193626753455953319781757734321610299968561723423290488210403212216221302784) * (1748190667057798644899534633593634424358329392328603769146333350975798082880193626753455953319781757734321610299968561723423290488210403212216221302784 : Int) = (-32135713394800804681879068255337433192914376942683409034587416463141658899093958709786904669844327565185231126713601955295005785612864636956935575941 : Int) * 1748190667057798644899534633593634424358329392328603769146333350975798082880193626753455953319781757734321610299968561723423290488210403212216221302784 * 1079484741576 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082P06LogY) * q11EdgeS002G032082P06LogP6) / ((1 : Rat) - (q11EdgeS002G032082P06LogY ^ 2))))) + ((q11EdgeS002G032082P06LogUp - q11EdgeS002G032082P06LogDown) / q11EdgeS002G032082P06LogDown)) = N3.frac (-32135713394800804681879068255337433192914376942683409034587416463141658899093958709786904669844327565185231126713601955295005785612864636956935575941) (1748190667057798644899534633593634424358329392328603769146333350975798082880193626753455953319781757734321610299968561723423290488210403212216221302784) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G032082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1748190667057798644899534633593634424358329392328603769146333350975798082880193626753455953319781757734321610299968561723423290488210403212216221302784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (833602269677066156816260639950577938250698753513624081204573321807765046539398969055870033893481139056359105253204613553725857967477037054164992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-32135713394800804681879068255337433192914376942683409034587416463141658899093958709786904669844327565185231126713601955295005785612864636956935575941 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1748190667057798644899534633593634424358329392328603769146333350975798082880193626753455953319781757734321610299968561723423290488210403212216221302784) * (833602269677066156816260639950577938250698753513624081204573321807765046539398969055870033893481139056359105253204613553725857967477037054164992000000000000000000000 : Int) = (562485560683022683632561506386105805365457456533195016183647397113918161597745218885509907524199262908116504144928545670362329508068888343268561495824150516522479031 : Int) * 1748190667057798644899534633593634424358329392328603769146333350975798082880193626753455953319781757734321610299968561723423290488210403212216221302784 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082P06LogY) * q11EdgeS002G032082P06LogP6) / ((1 : Rat) - (q11EdgeS002G032082P06LogY ^ 2))))) + ((q11EdgeS002G032082P06LogUp - q11EdgeS002G032082P06LogDown) / q11EdgeS002G032082P06LogDown)) + ((q11EdgeS002G032082P06LogK : Rat) * L2.hi)) = N3.frac (562485560683022683632561506386105805365457456533195016183647397113918161597745218885509907524199262908116504144928545670362329508068888343268561495824150516522479031) (833602269677066156816260639950577938250698753513624081204573321807765046539398969055870033893481139056359105253204613553725857967477037054164992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (277867423225688718938753546650192646083566251171208027068191107269255015513132989685290011297827046352119701751068204517908619322492345684721664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (741911864834 : Int) * 277867423225688718938753546650192646083566251171208027068191107269255015513132989685290011297827046352119701751068204517908619322492345684721664000000000000000000000 ≤ (187495186894083487085958558527973322593570471857656831379478516438047158368725130307063151387782726163774678449129531743184011984717073389164115917820675929516781763 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90035467677432293594674433948223576363277268545165093590482643392133038577517232325506112643475731166491791815228099262059969295867852331399861731578561345081049088 rfl
  have hInt115 : (187495186894083487085958558527973322593570471857656831379478516438047158368725130307063151387782726163774678449129531743184011984717073389164115917820675929516781763 : Int) * 1099511627776 < ((741911864834 : Int)+1) * 277867423225688718938753546650192646083566251171208027068191107269255015513132989685290011297827046352119701751068204517908619322492345684721664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187831955548256425344079112701969069720288982626042933477708463877121976935615757359783898654351315185627909935840105255848650026624493353321802268421438654918950911 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082P06LogY) * q11EdgeS002G032082P06LogP6) / ((1 : Rat) - (q11EdgeS002G032082P06LogY ^ 2))))) + ((q11EdgeS002G032082P06LogK : Rat) * L2.lo))) = N3.frac (741911864834) 1099511627776 := root129_rdn_cert (741911864834 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (833602269677066156816260639950577938250698753513624081204573321807765046539398969055870033893481139056359105253204613553725857967477037054164992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((741911864836 : Int)-1) * 833602269677066156816260639950577938250698753513624081204573321807765046539398969055870033893481139056359105253204613553725857967477037054164992000000000000000000000 < (562485560683022683632561506386105805365457456533195016183647397113918161597745218885509907524199262908116504144928545670362329508068888343268561495824150516522479031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285571613551096725882032803552172634587167356484346640660103302010206115811418852400314043879221050803956563758174290116869407754063784106712841074062102269637165055 rfl
  have hInt119 : (562485560683022683632561506386105805365457456533195016183647397113918161597745218885509907524199262908116504144928545670362329508068888343268561495824150516522479031 : Int) * 1099511627776 ≤ (741911864836 : Int) * 833602269677066156816260639950577938250698753513624081204573321807765046539398969055870033893481139056359105253204613553725857967477037054164992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 548030656125969430934227836398405303663531397029277440544470019797558930727980116655555990014260088252402541495030323436856450213413252947452150925937897730362834944 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082P06LogY) * q11EdgeS002G032082P06LogP6) / ((1 : Rat) - (q11EdgeS002G032082P06LogY ^ 2))))) + ((q11EdgeS002G032082P06LogUp - q11EdgeS002G032082P06LogDown) / q11EdgeS002G032082P06LogDown)) + ((q11EdgeS002G032082P06LogK : Rat) * L2.hi))) = N3.frac (741911864836) 1099511627776 := root129_rup_cert (741911864836 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G032082P06LogPositive.lo = N3.frac (370955932417) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G032082P06LogPositive.hi = N3.frac (185477966209) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (741911864834 : Int) * 549755813888 = (370955932417 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082P06LogY) * q11EdgeS002G032082P06LogP6) / ((1 : Rat) - (q11EdgeS002G032082P06LogY ^ 2))))) + ((q11EdgeS002G032082P06LogK : Rat) * L2.lo))) = q11EdgeS002G032082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (741911864836 : Int) * 274877906944 = (185477966209 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G032082P06LogY * q11EdgeS002G032082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082P06LogY) * q11EdgeS002G032082P06LogP6) / ((1 : Rat) - (q11EdgeS002G032082P06LogY ^ 2))))) + ((q11EdgeS002G032082P06LogUp - q11EdgeS002G032082P06LogDown) / q11EdgeS002G032082P06LogDown)) + ((q11EdgeS002G032082P06LogK : Rat) * L2.hi))) = q11EdgeS002G032082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G032082P06LogValue : QI := ⟨((370955932417 : Rat) / 549755813888), ((185477966209 : Rat) / 274877906944)⟩
theorem q11EdgeS002G032082P06LogValue_exact : logI q11EdgeS002G032082P06LogArgument = q11EdgeS002G032082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G032082P06LogArgument q11EdgeS002G032082P06LogK q11EdgeS002G032082P06LogPositive q11EdgeS002G032082P06LogValue q11EdgeS002G032082P06LogK_exact q11EdgeS002G032082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P06LogArgument = N3.frac (49826648029192171455247152922858869465283681) (25375522585510466609490674353897242025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25375522585510466609490674353897242025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25375522585510466609490674353897242024999999 rfl
  have hInt7 : (0 : Int) * 25375522585510466609490674353897242025000000 < (49826648029192171455247152922858869465283681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49826648029192171455247152922858869465283680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G032082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G032082P06LogPositive.lo = N3.frac (370955932417) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G032082P06LogPositive.hi = N3.frac (185477966209) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G032082P06LogValue.lo = N3.frac (370955932417) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G032082P06LogValue.hi = N3.frac (185477966209) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (370955932417 : Int) * 549755813888 = (370955932417 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G032082P06LogPositive.lo = q11EdgeS002G032082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (185477966209 : Int) * 274877906944 = (185477966209 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G032082P06LogPositive.hi = q11EdgeS002G032082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G032082P06AtanMagnitude : Rat := ((6988968383349308101041 : Rat) / 990438774350000000000)
def q11EdgeS002G032082P06AtanReduced : Rat := ((990438774350000000000 : Rat) / 6988968383349308101041)
def q11EdgeS002G032082P06AtanRatio : Rat := ((-3027213285949308101041 : Rat) / 28946312307747232404164)
def q11EdgeS002G032082P06AtanDown : Rat := ((-114987227813 : Rat) / 1099511627776)
def q11EdgeS002G032082P06AtanUp : Rat := ((-28746806953 : Rat) / 274877906944)
def q11EdgeS002G032082P06AtanIndex : Nat := 1
theorem q11EdgeS002G032082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G032082P06AtanArgument = q11EdgeS002G032082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G032082P06AtanArgument = N3.frac (6988968383349308101041) (990438774350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt5 : (0 : Int) * 990438774350000000000 ≤ (6988968383349308101041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6988968383349308101041 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G032082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G032082P06AtanMagnitude = N3.frac (6988968383349308101041) (990438774350000000000) := rfl
  have hInt8 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6988968383349308101041 : Int) * 990438774350000000000 = (6988968383349308101041 : Int) * 990438774350000000000 := rfl
  have hBridge11 : q11EdgeS002G032082P06AtanArgument = q11EdgeS002G032082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G032082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G032082P06AtanMagnitude = q11EdgeS002G032082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G032082P06AtanMagnitude = N3.frac (6988968383349308101041) (990438774350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt5 : (1 : Int) * 990438774350000000000 < (6988968383349308101041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5998529608999308101040 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G032082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6988968383349308101041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6988968383349308101041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 990438774350000000000 * (6988968383349308101041 : Int) = (990438774350000000000 : Int) * 1 * (6988968383349308101041 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G032082P06AtanMagnitude) = N3.frac (990438774350000000000) (6988968383349308101041) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G032082P06AtanReduced = N3.frac (990438774350000000000) (6988968383349308101041) := rfl
  have hInt14 : (6988968383349308101041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6988968383349308101041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (990438774350000000000 : Int) * 6988968383349308101041 = (990438774350000000000 : Int) * 6988968383349308101041 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G032082P06AtanMagnitude) = q11EdgeS002G032082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G032082P06AtanIndex_exact : atIdx q11EdgeS002G032082P06AtanReduced = q11EdgeS002G032082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G032082P06AtanReduced = N3.frac (990438774350000000000) (6988968383349308101041) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (6988968383349308101041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6988968383349308101040 rfl
  have hInt12 : (1 : Int) * 6988968383349308101041 ≤ (990438774350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 934541811450691898959 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G032082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (6988968383349308101041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6988968383349308101040 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (990438774350000000000 : Int) * 8 < (3 : Int) * 6988968383349308101041 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13043394955247924303122 rfl
  have hBridge25 : q11EdgeS002G032082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G032082P06AtanIndex]
theorem q11EdgeS002G032082P06AtanRatio_exact : (q11EdgeS002G032082P06AtanReduced - (q11EdgeS002G032082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G032082P06AtanReduced * ((q11EdgeS002G032082P06AtanIndex : Rat) / 4)) = q11EdgeS002G032082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G032082P06AtanReduced = N3.frac (990438774350000000000) (6988968383349308101041) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G032082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G032082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G032082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G032082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6988968383349308101041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27955873533397232404164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((990438774350000000000 : Int) * 4 - (1 : Int) * 6988968383349308101041) * (27955873533397232404164 : Int) = (-3027213285949308101041 : Int) * 6988968383349308101041 * 4 := rfl
  have hBridge16 : (q11EdgeS002G032082P06AtanReduced - ((q11EdgeS002G032082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3027213285949308101041) (27955873533397232404164) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6988968383349308101041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6988968383349308101041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (990438774350000000000 : Int) * (1 : Int) * (6988968383349308101041 : Int) = (247609693587500000000 : Int) * 6988968383349308101041 * 4 := rfl
  have hBridge22 : (q11EdgeS002G032082P06AtanReduced * ((q11EdgeS002G032082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (247609693587500000000) (6988968383349308101041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6988968383349308101041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6988968383349308101041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 6988968383349308101041 + (247609693587500000000 : Int) * 1) * (6988968383349308101041 : Int) = (7236578076936808101041 : Int) * 1 * 6988968383349308101041 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G032082P06AtanReduced * ((q11EdgeS002G032082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (7236578076936808101041) (6988968383349308101041) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (27955873533397232404164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6988968383349308101041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28946312307747232404164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7236578076936808101041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3027213285949308101041 : Int) * 6988968383349308101041 * (28946312307747232404164 : Int) = (-3027213285949308101041 : Int) * 27955873533397232404164 * (7236578076936808101041 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G032082P06AtanReduced - ((q11EdgeS002G032082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G032082P06AtanReduced * ((q11EdgeS002G032082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3027213285949308101041) (28946312307747232404164) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G032082P06AtanRatio = N3.frac (-3027213285949308101041) (28946312307747232404164) := rfl
  have hInt35 : (28946312307747232404164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (28946312307747232404164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3027213285949308101041 : Int) * 28946312307747232404164 = (-3027213285949308101041 : Int) * 28946312307747232404164 := rfl
  have hBridge38 : ((q11EdgeS002G032082P06AtanReduced - ((q11EdgeS002G032082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G032082P06AtanReduced * ((q11EdgeS002G032082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G032082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G032082P06AtanDown_exact : rdn q11EdgeS002G032082P06AtanRatio = q11EdgeS002G032082P06AtanDown := by
  have hBridge1 : q11EdgeS002G032082P06AtanRatio = N3.frac (-3027213285949308101041) (28946312307747232404164) := rfl
  have hInt2 : 0 < (28946312307747232404164 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-114987227813 : Int) * 28946312307747232404164 ≤ (-3027213285949308101041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17919277681328167698516 rfl
  have hInt4 : (-3027213285949308101041 : Int) * 1099511627776 < ((-114987227813 : Int)+1) * 28946312307747232404164 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11027034626419064705647 rfl
  have hBridge5 : (rdn q11EdgeS002G032082P06AtanRatio) = N3.frac (-114987227813) 1099511627776 := root129_rdn_cert (-114987227813 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G032082P06AtanDown = N3.frac (-114987227813) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-114987227813 : Int) * 1099511627776 = (-114987227813 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G032082P06AtanRatio) = q11EdgeS002G032082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G032082P06AtanUp_exact : rup q11EdgeS002G032082P06AtanRatio = q11EdgeS002G032082P06AtanUp := by
  have hBridge1 : q11EdgeS002G032082P06AtanRatio = N3.frac (-3027213285949308101041) (28946312307747232404164) := rfl
  have hInt2 : 0 < (28946312307747232404164 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-114987227812 : Int)-1) * 28946312307747232404164 < (-3027213285949308101041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17919277681328167698515 rfl
  have hInt4 : (-3027213285949308101041 : Int) * 1099511627776 ≤ (-114987227812 : Int) * 28946312307747232404164 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11027034626419064705648 rfl
  have hBridge5 : (rup q11EdgeS002G032082P06AtanRatio) = N3.frac (-114987227812) 1099511627776 := root129_rup_cert (-114987227812 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G032082P06AtanUp = N3.frac (-28746806953) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-114987227812 : Int) * 274877906944 = (-28746806953 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G032082P06AtanRatio) = q11EdgeS002G032082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G032082P06AtanH0 : Rat := ((8915088538874395672034084833098959075551289177584729048013851742956221318401541035914350792627758565785842899519386503554013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G032082P06AtanH1 : Rat := ((2451001010575426317875580390858755908859450554867147638870404392270374780307657612711026479463294683 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G032082P06AtanH2 : Rat := ((1214940244018974000401964773026794093276612471026511114027418116962906628013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G032082P06AtanH3 : Rat := ((143468869993928506067309046057901549543736386003279 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G032082P06AtanH4 : Rat := ((13179185452719852074901215 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G032082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G032082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G032082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G032082P06AtanP1 : Rat := ((13222062560118760762969 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G032082P06AtanP2 : Rat := ((174822938343694278075313002800100979001694961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G032082P06AtanP3 : Rat := ((2311519827724110631768004492218694139733683546035245301512562699209 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G032082P06AtanP4 : Rat := ((30563059771123131051956165619942339939962657124560274697941113801836564910936510892791521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G032082P06AtanP5 : Rat := ((404106688322439012529128765762373292087940975737822791360443831775718216836443141934875857265500460396213985849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G032082P06AtanP6 : Rat := ((5343123913961702094070813103016616044618693339913487266884478005517545762891250692065336199618451032786692484720707854438415809225681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G032082P06AtanH6_exact : hsum (-q11EdgeS002G032082P06AtanDown ^ 2) 6 0 = q11EdgeS002G032082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G032082P06AtanDown = N3.frac (-114987227813) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-114987227813 : Int) * (-114987227813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13222062560118760762969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082P06AtanDown * q11EdgeS002G032082P06AtanDown) = N3.frac (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P06AtanDown ^ 2) = (q11EdgeS002G032082P06AtanDown * q11EdgeS002G032082P06AtanDown) := pow_two q11EdgeS002G032082P06AtanDown
  have hBridge8 : (q11EdgeS002G032082P06AtanDown ^ 2) = N3.frac (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P06AtanDown ^ 2)) = N3.frac (-13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G032082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G032082P06AtanH5_exact : hsum (-q11EdgeS002G032082P06AtanDown ^ 2) 5 1 = q11EdgeS002G032082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G032082P06AtanDown = N3.frac (-114987227813) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-114987227813 : Int) * (-114987227813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13222062560118760762969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082P06AtanDown * q11EdgeS002G032082P06AtanDown) = N3.frac (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P06AtanDown ^ 2) = (q11EdgeS002G032082P06AtanDown * q11EdgeS002G032082P06AtanDown) := pow_two q11EdgeS002G032082P06AtanDown
  have hBridge8 : (q11EdgeS002G032082P06AtanDown ^ 2) = N3.frac (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P06AtanDown ^ 2)) = N3.frac (-13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13222062560118760762969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P06AtanDown ^ 2)) * q11EdgeS002G032082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G032082P06AtanDown ^ 2)) * q11EdgeS002G032082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G032082P06AtanDown ^ 2)) * q11EdgeS002G032082P06AtanH6)) = q11EdgeS002G032082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P06AtanDown ^ 2) 5 0 q11EdgeS002G032082P06AtanH6 q11EdgeS002G032082P06AtanH5 q11EdgeS002G032082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c4e9d551a0c4bcce : q11EdgeS002G032082P06AtanH4 = N3.frac (13179185452719852074901215) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G032082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P06AtanH4_exact : hsum (-q11EdgeS002G032082P06AtanDown ^ 2) 4 2 = q11EdgeS002G032082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G032082P06AtanDown = N3.frac (-114987227813) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-114987227813 : Int) * (-114987227813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13222062560118760762969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082P06AtanDown * q11EdgeS002G032082P06AtanDown) = N3.frac (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P06AtanDown ^ 2) = (q11EdgeS002G032082P06AtanDown * q11EdgeS002G032082P06AtanDown) := pow_two q11EdgeS002G032082P06AtanDown
  have hBridge8 : (q11EdgeS002G032082P06AtanDown ^ 2) = N3.frac (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P06AtanDown ^ 2)) = N3.frac (-13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P06AtanH4 = N3.frac (13179185452719852074901215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c4e9d551a0c4bcce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13222062560118760762969 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13222062560118760762969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P06AtanDown ^ 2)) * q11EdgeS002G032082P06AtanH5) = N3.frac (-13222062560118760762969) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13222062560118760762969 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13179185452719852074901215 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G032082P06AtanDown ^ 2)) * q11EdgeS002G032082P06AtanH5)) = N3.frac (13179185452719852074901215) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13179185452719852074901215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13179185452719852074901215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G032082P06AtanDown ^ 2)) * q11EdgeS002G032082P06AtanH5)) = q11EdgeS002G032082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P06AtanDown ^ 2) 4 1 q11EdgeS002G032082P06AtanH5 q11EdgeS002G032082P06AtanH4 q11EdgeS002G032082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b70c001ed75ec072 : q11EdgeS002G032082P06AtanH3 = N3.frac (143468869993928506067309046057901549543736386003279) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G032082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P06AtanH3_exact : hsum (-q11EdgeS002G032082P06AtanDown ^ 2) 3 3 = q11EdgeS002G032082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G032082P06AtanDown = N3.frac (-114987227813) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-114987227813 : Int) * (-114987227813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13222062560118760762969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082P06AtanDown * q11EdgeS002G032082P06AtanDown) = N3.frac (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P06AtanDown ^ 2) = (q11EdgeS002G032082P06AtanDown * q11EdgeS002G032082P06AtanDown) := pow_two q11EdgeS002G032082P06AtanDown
  have hBridge8 : (q11EdgeS002G032082P06AtanDown ^ 2) = N3.frac (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P06AtanDown ^ 2)) = N3.frac (-13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P06AtanH3 = N3.frac (143468869993928506067309046057901549543736386003279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b70c001ed75ec072
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P06AtanH4 = N3.frac (13179185452719852074901215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c4e9d551a0c4bcce
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13222062560118760762969 : Int) * (13179185452719852074901215 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-174256014547268976407964625858638486028705107335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P06AtanDown ^ 2)) * q11EdgeS002G032082P06AtanH4) = N3.frac (-174256014547268976407964625858638486028705107335) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-174256014547268976407964625858638486028705107335 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143468869993928506067309046057901549543736386003279 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G032082P06AtanDown ^ 2)) * q11EdgeS002G032082P06AtanH4)) = N3.frac (143468869993928506067309046057901549543736386003279) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143468869993928506067309046057901549543736386003279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143468869993928506067309046057901549543736386003279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G032082P06AtanDown ^ 2)) * q11EdgeS002G032082P06AtanH4)) = q11EdgeS002G032082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P06AtanDown ^ 2) 3 2 q11EdgeS002G032082P06AtanH4 q11EdgeS002G032082P06AtanH3 q11EdgeS002G032082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5c555dadc74fdb0e : q11EdgeS002G032082P06AtanH2 = N3.frac (1214940244018974000401964773026794093276612471026511114027418116962906628013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G032082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P06AtanH2_exact : hsum (-q11EdgeS002G032082P06AtanDown ^ 2) 2 4 = q11EdgeS002G032082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G032082P06AtanDown = N3.frac (-114987227813) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-114987227813 : Int) * (-114987227813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13222062560118760762969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082P06AtanDown * q11EdgeS002G032082P06AtanDown) = N3.frac (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P06AtanDown ^ 2) = (q11EdgeS002G032082P06AtanDown * q11EdgeS002G032082P06AtanDown) := pow_two q11EdgeS002G032082P06AtanDown
  have hBridge8 : (q11EdgeS002G032082P06AtanDown ^ 2) = N3.frac (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P06AtanDown ^ 2)) = N3.frac (-13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P06AtanH2 = N3.frac (1214940244018974000401964773026794093276612471026511114027418116962906628013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5c555dadc74fdb0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P06AtanH3 = N3.frac (143468869993928506067309046057901549543736386003279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b70c001ed75ec072
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13222062560118760762969 : Int) * (143468869993928506067309046057901549543736386003279 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1896954374489267999852078997609687638366773901658564790170996106575775351 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P06AtanDown ^ 2)) * q11EdgeS002G032082P06AtanH3) = N3.frac (-1896954374489267999852078997609687638366773901658564790170996106575775351) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1896954374489267999852078997609687638366773901658564790170996106575775351 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1214940244018974000401964773026794093276612471026511114027418116962906628013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G032082P06AtanDown ^ 2)) * q11EdgeS002G032082P06AtanH3)) = N3.frac (1214940244018974000401964773026794093276612471026511114027418116962906628013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1214940244018974000401964773026794093276612471026511114027418116962906628013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1214940244018974000401964773026794093276612471026511114027418116962906628013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G032082P06AtanDown ^ 2)) * q11EdgeS002G032082P06AtanH3)) = q11EdgeS002G032082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P06AtanDown ^ 2) 2 3 q11EdgeS002G032082P06AtanH3 q11EdgeS002G032082P06AtanH2 q11EdgeS002G032082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b7c01420e28bda4e : q11EdgeS002G032082P06AtanH1 = N3.frac (2451001010575426317875580390858755908859450554867147638870404392270374780307657612711026479463294683) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G032082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P06AtanH1_exact : hsum (-q11EdgeS002G032082P06AtanDown ^ 2) 1 5 = q11EdgeS002G032082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G032082P06AtanDown = N3.frac (-114987227813) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-114987227813 : Int) * (-114987227813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13222062560118760762969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082P06AtanDown * q11EdgeS002G032082P06AtanDown) = N3.frac (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P06AtanDown ^ 2) = (q11EdgeS002G032082P06AtanDown * q11EdgeS002G032082P06AtanDown) := pow_two q11EdgeS002G032082P06AtanDown
  have hBridge8 : (q11EdgeS002G032082P06AtanDown ^ 2) = N3.frac (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P06AtanDown ^ 2)) = N3.frac (-13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P06AtanH1 = N3.frac (2451001010575426317875580390858755908859450554867147638870404392270374780307657612711026479463294683) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b7c01420e28bda4e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P06AtanH2 = N3.frac (1214940244018974000401964773026794093276612471026511114027418116962906628013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5c555dadc74fdb0e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13222062560118760762969 : Int) * (1214940244018974000401964773026794093276612471026511114027418116962906628013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-16064015913224827290669679767076783506673168454786310418428664764289002968982222565494730948450597 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P06AtanDown ^ 2)) * q11EdgeS002G032082P06AtanH2) = N3.frac (-16064015913224827290669679767076783506673168454786310418428664764289002968982222565494730948450597) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-16064015913224827290669679767076783506673168454786310418428664764289002968982222565494730948450597 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2451001010575426317875580390858755908859450554867147638870404392270374780307657612711026479463294683 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G032082P06AtanDown ^ 2)) * q11EdgeS002G032082P06AtanH2)) = N3.frac (2451001010575426317875580390858755908859450554867147638870404392270374780307657612711026479463294683) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2451001010575426317875580390858755908859450554867147638870404392270374780307657612711026479463294683 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2451001010575426317875580390858755908859450554867147638870404392270374780307657612711026479463294683 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G032082P06AtanDown ^ 2)) * q11EdgeS002G032082P06AtanH2)) = q11EdgeS002G032082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P06AtanDown ^ 2) 1 4 q11EdgeS002G032082P06AtanH2 q11EdgeS002G032082P06AtanH1 q11EdgeS002G032082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6b7d5c945ee32ec0 : q11EdgeS002G032082P06AtanH0 = N3.frac (8915088538874395672034084833098959075551289177584729048013851742956221318401541035914350792627758565785842899519386503554013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G032082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P06AtanH0_exact : hsum (-q11EdgeS002G032082P06AtanDown ^ 2) 0 6 = q11EdgeS002G032082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G032082P06AtanDown = N3.frac (-114987227813) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-114987227813 : Int) * (-114987227813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13222062560118760762969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082P06AtanDown * q11EdgeS002G032082P06AtanDown) = N3.frac (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P06AtanDown ^ 2) = (q11EdgeS002G032082P06AtanDown * q11EdgeS002G032082P06AtanDown) := pow_two q11EdgeS002G032082P06AtanDown
  have hBridge8 : (q11EdgeS002G032082P06AtanDown ^ 2) = N3.frac (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P06AtanDown ^ 2)) = N3.frac (-13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P06AtanH0 = N3.frac (8915088538874395672034084833098959075551289177584729048013851742956221318401541035914350792627758565785842899519386503554013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6b7d5c945ee32ec0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P06AtanH1 = N3.frac (2451001010575426317875580390858755908859450554867147638870404392270374780307657612711026479463294683) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b7c01420e28bda4e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13222062560118760762969 : Int) * (2451001010575426317875580390858755908859450554867147638870404392270374780307657612711026479463294683 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-32407288696742591123675097891477069001141394568530423944382927457122691886813703477370356487919020139561591366183560993827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P06AtanDown ^ 2)) * q11EdgeS002G032082P06AtanH1) = N3.frac (-32407288696742591123675097891477069001141394568530423944382927457122691886813703477370356487919020139561591366183560993827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-32407288696742591123675097891477069001141394568530423944382927457122691886813703477370356487919020139561591366183560993827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8915088538874395672034084833098959075551289177584729048013851742956221318401541035914350792627758565785842899519386503554013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G032082P06AtanDown ^ 2)) * q11EdgeS002G032082P06AtanH1)) = N3.frac (8915088538874395672034084833098959075551289177584729048013851742956221318401541035914350792627758565785842899519386503554013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8915088538874395672034084833098959075551289177584729048013851742956221318401541035914350792627758565785842899519386503554013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8915088538874395672034084833098959075551289177584729048013851742956221318401541035914350792627758565785842899519386503554013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G032082P06AtanDown ^ 2)) * q11EdgeS002G032082P06AtanH1)) = q11EdgeS002G032082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P06AtanDown ^ 2) 0 5 q11EdgeS002G032082P06AtanH1 q11EdgeS002G032082P06AtanH0 q11EdgeS002G032082P06AtanH1_exact hBridge33
theorem q11EdgeS002G032082P06AtanP0_exact : (q11EdgeS002G032082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G032082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G032082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G032082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_027a7cb5a2287b80 : q11EdgeS002G032082P06AtanP1 = N3.frac (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G032082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P06AtanP1_exact : (q11EdgeS002G032082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G032082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G032082P06AtanP1 = N3.frac (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_027a7cb5a2287b80
  have hBridge2 : q11EdgeS002G032082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G032082P06AtanDown = N3.frac (-114987227813) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-114987227813 : Int) * (-114987227813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13222062560118760762969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082P06AtanDown * q11EdgeS002G032082P06AtanDown) = N3.frac (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P06AtanDown ^ 2) = (q11EdgeS002G032082P06AtanDown * q11EdgeS002G032082P06AtanDown) := pow_two q11EdgeS002G032082P06AtanDown
  have hBridge10 : (q11EdgeS002G032082P06AtanDown ^ 2) = N3.frac (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13222062560118760762969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13222062560118760762969 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P06AtanP0 * (q11EdgeS002G032082P06AtanDown ^ 2)) = N3.frac (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13222062560118760762969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13222062560118760762969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P06AtanP0 * (q11EdgeS002G032082P06AtanDown ^ 2)) = q11EdgeS002G032082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P06AtanDown ^ 2) 0 q11EdgeS002G032082P06AtanP0 q11EdgeS002G032082P06AtanP1 q11EdgeS002G032082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_debd83417c949baa : q11EdgeS002G032082P06AtanP2 = N3.frac (174822938343694278075313002800100979001694961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G032082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P06AtanP2_exact : (q11EdgeS002G032082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G032082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G032082P06AtanP2 = N3.frac (174822938343694278075313002800100979001694961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_debd83417c949baa
  have hBridge2 : q11EdgeS002G032082P06AtanP1 = N3.frac (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_027a7cb5a2287b80
  have hBridge3 : q11EdgeS002G032082P06AtanDown = N3.frac (-114987227813) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-114987227813 : Int) * (-114987227813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13222062560118760762969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082P06AtanDown * q11EdgeS002G032082P06AtanDown) = N3.frac (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P06AtanDown ^ 2) = (q11EdgeS002G032082P06AtanDown * q11EdgeS002G032082P06AtanDown) := pow_two q11EdgeS002G032082P06AtanDown
  have hBridge10 : (q11EdgeS002G032082P06AtanDown ^ 2) = N3.frac (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13222062560118760762969 : Int) * (13222062560118760762969 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (174822938343694278075313002800100979001694961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P06AtanP1 * (q11EdgeS002G032082P06AtanDown ^ 2)) = N3.frac (174822938343694278075313002800100979001694961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (174822938343694278075313002800100979001694961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (174822938343694278075313002800100979001694961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P06AtanP1 * (q11EdgeS002G032082P06AtanDown ^ 2)) = q11EdgeS002G032082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P06AtanDown ^ 2) 1 q11EdgeS002G032082P06AtanP1 q11EdgeS002G032082P06AtanP2 q11EdgeS002G032082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d3b65928b3b3f6bd : q11EdgeS002G032082P06AtanP3 = N3.frac (2311519827724110631768004492218694139733683546035245301512562699209) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G032082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P06AtanP3_exact : (q11EdgeS002G032082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G032082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G032082P06AtanP3 = N3.frac (2311519827724110631768004492218694139733683546035245301512562699209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d3b65928b3b3f6bd
  have hBridge2 : q11EdgeS002G032082P06AtanP2 = N3.frac (174822938343694278075313002800100979001694961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_debd83417c949baa
  have hBridge3 : q11EdgeS002G032082P06AtanDown = N3.frac (-114987227813) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-114987227813 : Int) * (-114987227813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13222062560118760762969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082P06AtanDown * q11EdgeS002G032082P06AtanDown) = N3.frac (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P06AtanDown ^ 2) = (q11EdgeS002G032082P06AtanDown * q11EdgeS002G032082P06AtanDown) := pow_two q11EdgeS002G032082P06AtanDown
  have hBridge10 : (q11EdgeS002G032082P06AtanDown ^ 2) = N3.frac (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (174822938343694278075313002800100979001694961 : Int) * (13222062560118760762969 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2311519827724110631768004492218694139733683546035245301512562699209 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P06AtanP2 * (q11EdgeS002G032082P06AtanDown ^ 2)) = N3.frac (2311519827724110631768004492218694139733683546035245301512562699209) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2311519827724110631768004492218694139733683546035245301512562699209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2311519827724110631768004492218694139733683546035245301512562699209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P06AtanP2 * (q11EdgeS002G032082P06AtanDown ^ 2)) = q11EdgeS002G032082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P06AtanDown ^ 2) 2 q11EdgeS002G032082P06AtanP2 q11EdgeS002G032082P06AtanP3 q11EdgeS002G032082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ad51ff9b416de655 : q11EdgeS002G032082P06AtanP4 = N3.frac (30563059771123131051956165619942339939962657124560274697941113801836564910936510892791521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G032082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P06AtanP4_exact : (q11EdgeS002G032082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G032082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G032082P06AtanP4 = N3.frac (30563059771123131051956165619942339939962657124560274697941113801836564910936510892791521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ad51ff9b416de655
  have hBridge2 : q11EdgeS002G032082P06AtanP3 = N3.frac (2311519827724110631768004492218694139733683546035245301512562699209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d3b65928b3b3f6bd
  have hBridge3 : q11EdgeS002G032082P06AtanDown = N3.frac (-114987227813) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-114987227813 : Int) * (-114987227813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13222062560118760762969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082P06AtanDown * q11EdgeS002G032082P06AtanDown) = N3.frac (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P06AtanDown ^ 2) = (q11EdgeS002G032082P06AtanDown * q11EdgeS002G032082P06AtanDown) := pow_two q11EdgeS002G032082P06AtanDown
  have hBridge10 : (q11EdgeS002G032082P06AtanDown ^ 2) = N3.frac (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2311519827724110631768004492218694139733683546035245301512562699209 : Int) * (13222062560118760762969 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (30563059771123131051956165619942339939962657124560274697941113801836564910936510892791521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P06AtanP3 * (q11EdgeS002G032082P06AtanDown ^ 2)) = N3.frac (30563059771123131051956165619942339939962657124560274697941113801836564910936510892791521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30563059771123131051956165619942339939962657124560274697941113801836564910936510892791521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (30563059771123131051956165619942339939962657124560274697941113801836564910936510892791521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P06AtanP3 * (q11EdgeS002G032082P06AtanDown ^ 2)) = q11EdgeS002G032082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P06AtanDown ^ 2) 3 q11EdgeS002G032082P06AtanP3 q11EdgeS002G032082P06AtanP4 q11EdgeS002G032082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7a5c2a626a9ad095 : q11EdgeS002G032082P06AtanP5 = N3.frac (404106688322439012529128765762373292087940975737822791360443831775718216836443141934875857265500460396213985849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G032082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P06AtanP5_exact : (q11EdgeS002G032082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G032082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G032082P06AtanP5 = N3.frac (404106688322439012529128765762373292087940975737822791360443831775718216836443141934875857265500460396213985849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7a5c2a626a9ad095
  have hBridge2 : q11EdgeS002G032082P06AtanP4 = N3.frac (30563059771123131051956165619942339939962657124560274697941113801836564910936510892791521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ad51ff9b416de655
  have hBridge3 : q11EdgeS002G032082P06AtanDown = N3.frac (-114987227813) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-114987227813 : Int) * (-114987227813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13222062560118760762969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082P06AtanDown * q11EdgeS002G032082P06AtanDown) = N3.frac (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P06AtanDown ^ 2) = (q11EdgeS002G032082P06AtanDown * q11EdgeS002G032082P06AtanDown) := pow_two q11EdgeS002G032082P06AtanDown
  have hBridge10 : (q11EdgeS002G032082P06AtanDown ^ 2) = N3.frac (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30563059771123131051956165619942339939962657124560274697941113801836564910936510892791521 : Int) * (13222062560118760762969 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (404106688322439012529128765762373292087940975737822791360443831775718216836443141934875857265500460396213985849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P06AtanP4 * (q11EdgeS002G032082P06AtanDown ^ 2)) = N3.frac (404106688322439012529128765762373292087940975737822791360443831775718216836443141934875857265500460396213985849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (404106688322439012529128765762373292087940975737822791360443831775718216836443141934875857265500460396213985849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (404106688322439012529128765762373292087940975737822791360443831775718216836443141934875857265500460396213985849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P06AtanP4 * (q11EdgeS002G032082P06AtanDown ^ 2)) = q11EdgeS002G032082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P06AtanDown ^ 2) 4 q11EdgeS002G032082P06AtanP4 q11EdgeS002G032082P06AtanP5 q11EdgeS002G032082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c661120be6ab7746 : q11EdgeS002G032082P06AtanP6 = N3.frac (5343123913961702094070813103016616044618693339913487266884478005517545762891250692065336199618451032786692484720707854438415809225681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G032082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P06AtanP6_exact : (q11EdgeS002G032082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G032082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G032082P06AtanP6 = N3.frac (5343123913961702094070813103016616044618693339913487266884478005517545762891250692065336199618451032786692484720707854438415809225681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c661120be6ab7746
  have hBridge2 : q11EdgeS002G032082P06AtanP5 = N3.frac (404106688322439012529128765762373292087940975737822791360443831775718216836443141934875857265500460396213985849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7a5c2a626a9ad095
  have hBridge3 : q11EdgeS002G032082P06AtanDown = N3.frac (-114987227813) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-114987227813 : Int) * (-114987227813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13222062560118760762969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082P06AtanDown * q11EdgeS002G032082P06AtanDown) = N3.frac (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P06AtanDown ^ 2) = (q11EdgeS002G032082P06AtanDown * q11EdgeS002G032082P06AtanDown) := pow_two q11EdgeS002G032082P06AtanDown
  have hBridge10 : (q11EdgeS002G032082P06AtanDown ^ 2) = N3.frac (13222062560118760762969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (404106688322439012529128765762373292087940975737822791360443831775718216836443141934875857265500460396213985849 : Int) * (13222062560118760762969 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5343123913961702094070813103016616044618693339913487266884478005517545762891250692065336199618451032786692484720707854438415809225681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P06AtanP5 * (q11EdgeS002G032082P06AtanDown ^ 2)) = N3.frac (5343123913961702094070813103016616044618693339913487266884478005517545762891250692065336199618451032786692484720707854438415809225681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5343123913961702094070813103016616044618693339913487266884478005517545762891250692065336199618451032786692484720707854438415809225681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5343123913961702094070813103016616044618693339913487266884478005517545762891250692065336199618451032786692484720707854438415809225681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P06AtanP5 * (q11EdgeS002G032082P06AtanDown ^ 2)) = q11EdgeS002G032082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P06AtanDown ^ 2) 5 q11EdgeS002G032082P06AtanP5 q11EdgeS002G032082P06AtanP6 q11EdgeS002G032082P06AtanP5_exact hBridge19
def q11EdgeS002G032082P06AtanSeries : QI := ⟨((-16110843165405355949356373989859136939187013950553697384192227642704273187079068629144686373864986180785127382690186490814498886833240466399358953643674306615517 : Rat) / (45045 * 2 ^ 520)), ((-16110843165260479056230766448817719144953163905039388620655784542431767616824747704203698863671297028047925266914276452913175914968658097401374031723092400662307 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G032082P06AtanShifted : QI := ⟨((2075757712162874201809235703567159077481371879738978545260531208033973060664440410554271240750781852425823286655244095432735876374177311510159715600187652668396257563032190899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2075757712176690739040188190715634830201747872228691271949712041217973148633313866694789458113170136117712364298591383405212385870028029459861700184045107175627721672870035533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G032082P06AtanPositive : QI := ⟨((21085615266283806190932780437149763626727684941703235285938070285454644005551387785913816489586717215368964461699261711005016829589704065947242071794569836967857198059275976627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21085615266297622728237457864264580234715432999139747614533050439120649020241398671892279880378629781723211989997019175356924184428817755596249152038981995240132253931745542221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G032082P06AtanValue : QI := ⟨((1572322688541 : Rat) / 1099511627776), ((1572322688543 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_48053119b7145833 : q11EdgeS002G032082P06AtanSeries.lo = N3.frac (-16110843165405355949356373989859136939187013950553697384192227642704273187079068629144686373864986180785127382690186490814498886833240466399358953643674306615517) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_472f6b937d4755b6 : q11EdgeS002G032082P06AtanSeries.hi = N3.frac (-16110843165260479056230766448817719144953163905039388620655784542431767616824747704203698863671297028047925266914276452913175914968658097401374031723092400662307) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P06AtanSeries_exact : atser q11EdgeS002G032082P06AtanRatio = q11EdgeS002G032082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G032082P06AtanRatio q11EdgeS002G032082P06AtanDown q11EdgeS002G032082P06AtanUp q11EdgeS002G032082P06AtanH0 q11EdgeS002G032082P06AtanP6 q11EdgeS002G032082P06AtanSeries
    q11EdgeS002G032082P06AtanDown_exact q11EdgeS002G032082P06AtanUp_exact q11EdgeS002G032082P06AtanH0_exact q11EdgeS002G032082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P06AtanDown = N3.frac (-114987227813) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G032082P06AtanUp = N3.frac (-28746806953) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G032082P06AtanH0 = N3.frac (8915088538874395672034084833098959075551289177584729048013851742956221318401541035914350792627758565785842899519386503554013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6b7d5c945ee32ec0
  have hBridge7 : q11EdgeS002G032082P06AtanP6 = N3.frac (5343123913961702094070813103016616044618693339913487266884478005517545762891250692065336199618451032786692484720707854438415809225681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c661120be6ab7746
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-114987227813 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114987227812 rfl
  have hBridge11 : q11EdgeS002G032082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-114987227813 : Int) * (8915088538874395672034084833098959075551289177584729048013851742956221318401541035914350792627758565785842899519386503554013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1025121316792615441732884545804518089993579967228776652153847385546914138824685208106951469347885195111578864857264164094162826981363569 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G032082P06AtanDown * q11EdgeS002G032082P06AtanH0) = N3.frac (-1025121316792615441732884545804518089993579967228776652153847385546914138824685208106951469347885195111578864857264164094162826981363569) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G032082P06AtanDown) = N3.frac (114987227813) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-114987227813) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (114987227813 : Int) * (5343123913961702094070813103016616044618693339913487266884478005517545762891250692065336199618451032786692484720707854438415809225681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (614391006727802450048159742830717066646920663795018006068520203174033905606229124873010725065962472585228540975355055736928561834254128277065653 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G032082P06AtanDown) * q11EdgeS002G032082P06AtanP6) = N3.frac (614391006727802450048159742830717066646920663795018006068520203174033905606229124873010725065962472585228540975355055736928561834254128277065653) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (614391006727802450048159742830717066646920663795018006068520203174033905606229124873010725065962472585228540975355055736928561834254128277065653 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (614391006727802450048159742830717066646920663795018006068520203174033905606229124873010725065962472585228540975355055736928561834254128277065653 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G032082P06AtanDown) * q11EdgeS002G032082P06AtanP6) / (13 : Rat)) = N3.frac (614391006727802450048159742830717066646920663795018006068520203174033905606229124873010725065962472585228540975355055736928561834254128277065653) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-1025121316792615441732884545804518089993579967228776652153847385546914138824685208106951469347885195111578864857264164094162826981363569 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (614391006727802450048159742830717066646920663795018006068520203174033905606229124873010725065962472585228540975355055736928561834254128277065653 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-16110843165405355949356373989859136939187013950553697384192227642704273187079068629144686373864986180785127382690186490814498886833240466399358953643674306615517 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G032082P06AtanDown * q11EdgeS002G032082P06AtanH0) - (((-q11EdgeS002G032082P06AtanDown) * q11EdgeS002G032082P06AtanP6) / (13 : Rat))) = N3.frac (-16110843165405355949356373989859136939187013950553697384192227642704273187079068629144686373864986180785127382690186490814498886833240466399358953643674306615517) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-1025121316792615441732884545804518089993579967228776652153847385546914138824685208106951469347885195111578864857264164094162826981363569 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (614391006727802450048159742830717066646920663795018006068520203174033905606229124873010725065962472585228540975355055736928561834254128277065653 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-16110843165401098219679750318880303192169197081281834223992128167922218342071072574178835206029616216460420262755170857025539676296983551465847572534714241640227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G032082P06AtanDown * q11EdgeS002G032082P06AtanH0) + (((-q11EdgeS002G032082P06AtanDown) * q11EdgeS002G032082P06AtanP6) / (13 : Rat))) = N3.frac (-16110843165401098219679750318880303192169197081281834223992128167922218342071072574178835206029616216460420262755170857025539676296983551465847572534714241640227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-28746806953 : Int) * 1099511627776 - (-114987227813 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G032082P06AtanUp - q11EdgeS002G032082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-16110843165401098219679750318880303192169197081281834223992128167922218342071072574178835206029616216460420262755170857025539676296983551465847572534714241640227 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-16110843165260479056230766448817719144953163905039388620655784542431767616824747704203698863671297028047925266914276452913175914968658097401374031723092400662307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G032082P06AtanDown * q11EdgeS002G032082P06AtanH0) + (((-q11EdgeS002G032082P06AtanDown) * q11EdgeS002G032082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G032082P06AtanUp - q11EdgeS002G032082P06AtanDown)) = N3.frac (-16110843165260479056230766448817719144953163905039388620655784542431767616824747704203698863671297028047925266914276452913175914968658097401374031723092400662307) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G032082P06AtanSeries.lo = N3.frac (-16110843165405355949356373989859136939187013950553697384192227642704273187079068629144686373864986180785127382690186490814498886833240466399358953643674306615517) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48053119b7145833
  have hBridge53 : q11EdgeS002G032082P06AtanSeries.hi = N3.frac (-16110843165260479056230766448817719144953163905039388620655784542431767616824747704203698863671297028047925266914276452913175914968658097401374031723092400662307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_472f6b937d4755b6
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-16110843165405355949356373989859136939187013950553697384192227642704273187079068629144686373864986180785127382690186490814498886833240466399358953643674306615517 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-16110843165405355949356373989859136939187013950553697384192227642704273187079068629144686373864986180785127382690186490814498886833240466399358953643674306615517 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G032082P06AtanDown * q11EdgeS002G032082P06AtanH0) - (((-q11EdgeS002G032082P06AtanDown) * q11EdgeS002G032082P06AtanP6) / (13 : Rat))) = q11EdgeS002G032082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-16110843165260479056230766448817719144953163905039388620655784542431767616824747704203698863671297028047925266914276452913175914968658097401374031723092400662307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-16110843165260479056230766448817719144953163905039388620655784542431767616824747704203698863671297028047925266914276452913175914968658097401374031723092400662307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G032082P06AtanDown * q11EdgeS002G032082P06AtanH0) + (((-q11EdgeS002G032082P06AtanDown) * q11EdgeS002G032082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G032082P06AtanUp - q11EdgeS002G032082P06AtanDown)) = q11EdgeS002G032082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a0bbde7a83b88786 : q11EdgeS002G032082P06AtanShifted.lo = N3.frac (2075757712162874201809235703567159077481371879738978545260531208033973060664440410554271240750781852425823286655244095432735876374177311510159715600187652668396257563032190899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_213897f15d1a7ed9 : q11EdgeS002G032082P06AtanShifted.hi = N3.frac (2075757712176690739040188190715634830201747872228691271949712041217973148633313866694789458113170136117712364298591383405212385870028029459861700184045107175627721672870035533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P06AtanShifted_exact : atanS q11EdgeS002G032082P06AtanReduced = q11EdgeS002G032082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G032082P06AtanReduced q11EdgeS002G032082P06AtanRatio q11EdgeS002G032082P06AtanIndex q11EdgeS002G032082P06AtanSeries q11EdgeS002G032082P06AtanShifted
    q11EdgeS002G032082P06AtanIndex_exact q11EdgeS002G032082P06AtanRatio_exact q11EdgeS002G032082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G032082P06AtanSeries.lo = N3.frac (-16110843165405355949356373989859136939187013950553697384192227642704273187079068629144686373864986180785127382690186490814498886833240466399358953643674306615517) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48053119b7145833
  have hBridge9 : q11EdgeS002G032082P06AtanSeries.hi = N3.frac (-16110843165260479056230766448817719144953163905039388620655784542431767616824747704203698863671297028047925266914276452913175914968658097401374031723092400662307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_472f6b937d4755b6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-16110843165405355949356373989859136939187013950553697384192227642704273187079068629144686373864986180785127382690186490814498886833240466399358953643674306615517 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2075757712162874201809235703567159077481371879738978545260531208033973060664440410554271240750781852425823286655244095432735876374177311510159715600187652668396257563032190899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G032082P06AtanSeries.lo) = N3.frac (2075757712162874201809235703567159077481371879738978545260531208033973060664440410554271240750781852425823286655244095432735876374177311510159715600187652668396257563032190899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-16110843165260479056230766448817719144953163905039388620655784542431767616824747704203698863671297028047925266914276452913175914968658097401374031723092400662307 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2075757712176690739040188190715634830201747872228691271949712041217973148633313866694789458113170136117712364298591383405212385870028029459861700184045107175627721672870035533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G032082P06AtanSeries.hi) = N3.frac (2075757712176690739040188190715634830201747872228691271949712041217973148633313866694789458113170136117712364298591383405212385870028029459861700184045107175627721672870035533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G032082P06AtanShifted.lo = N3.frac (2075757712162874201809235703567159077481371879738978545260531208033973060664440410554271240750781852425823286655244095432735876374177311510159715600187652668396257563032190899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0bbde7a83b88786
  have hBridge21 : q11EdgeS002G032082P06AtanShifted.hi = N3.frac (2075757712176690739040188190715634830201747872228691271949712041217973148633313866694789458113170136117712364298591383405212385870028029459861700184045107175627721672870035533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_213897f15d1a7ed9
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2075757712162874201809235703567159077481371879738978545260531208033973060664440410554271240750781852425823286655244095432735876374177311510159715600187652668396257563032190899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2075757712162874201809235703567159077481371879738978545260531208033973060664440410554271240750781852425823286655244095432735876374177311510159715600187652668396257563032190899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G032082P06AtanSeries.lo) = q11EdgeS002G032082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2075757712176690739040188190715634830201747872228691271949712041217973148633313866694789458113170136117712364298591383405212385870028029459861700184045107175627721672870035533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2075757712176690739040188190715634830201747872228691271949712041217973148633313866694789458113170136117712364298591383405212385870028029459861700184045107175627721672870035533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G032082P06AtanSeries.hi) = q11EdgeS002G032082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G032082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_cb024a41764ca913 : q11EdgeS002G032082P06AtanPositive.lo = N3.frac (21085615266283806190932780437149763626727684941703235285938070285454644005551387785913816489586717215368964461699261711005016829589704065947242071794569836967857198059275976627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1dfbd550e50df401 : q11EdgeS002G032082P06AtanPositive.hi = N3.frac (21085615266297622728237457864264580234715432999139747614533050439120649020241398671892279880378629781723211989997019175356924184428817755596249152038981995240132253931745542221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P06AtanPositive_exact : atanP q11EdgeS002G032082P06AtanMagnitude = q11EdgeS002G032082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G032082P06AtanMagnitude q11EdgeS002G032082P06AtanReduced q11EdgeS002G032082P06AtanShifted q11EdgeS002G032082P06AtanPositive
    q11EdgeS002G032082P06AtanReduced_exact q11EdgeS002G032082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P06AtanMagnitude = N3.frac (6988968383349308101041) (990438774350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt7 : (1 : Int) * 990438774350000000000 < (6988968383349308101041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5998529608999308101040 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G032082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G032082P06AtanShifted.lo = N3.frac (2075757712162874201809235703567159077481371879738978545260531208033973060664440410554271240750781852425823286655244095432735876374177311510159715600187652668396257563032190899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0bbde7a83b88786
  have hBridge24 : q11EdgeS002G032082P06AtanShifted.hi = N3.frac (2075757712176690739040188190715634830201747872228691271949712041217973148633313866694789458113170136117712364298591383405212385870028029459861700184045107175627721672870035533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_213897f15d1a7ed9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2075757712176690739040188190715634830201747872228691271949712041217973148633313866694789458113170136117712364298591383405212385870028029459861700184045107175627721672870035533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21085615266283806190932780437149763626727684941703235285938070285454644005551387785913816489586717215368964461699261711005016829589704065947242071794569836967857198059275976627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G032082P06AtanShifted.hi) = N3.frac (21085615266283806190932780437149763626727684941703235285938070285454644005551387785913816489586717215368964461699261711005016829589704065947242071794569836967857198059275976627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2075757712162874201809235703567159077481371879738978545260531208033973060664440410554271240750781852425823286655244095432735876374177311510159715600187652668396257563032190899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21085615266297622728237457864264580234715432999139747614533050439120649020241398671892279880378629781723211989997019175356924184428817755596249152038981995240132253931745542221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G032082P06AtanShifted.lo) = N3.frac (21085615266297622728237457864264580234715432999139747614533050439120649020241398671892279880378629781723211989997019175356924184428817755596249152038981995240132253931745542221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G032082P06AtanPositive.lo = N3.frac (21085615266283806190932780437149763626727684941703235285938070285454644005551387785913816489586717215368964461699261711005016829589704065947242071794569836967857198059275976627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb024a41764ca913
  have hBridge46 : q11EdgeS002G032082P06AtanPositive.hi = N3.frac (21085615266297622728237457864264580234715432999139747614533050439120649020241398671892279880378629781723211989997019175356924184428817755596249152038981995240132253931745542221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1dfbd550e50df401
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21085615266283806190932780437149763626727684941703235285938070285454644005551387785913816489586717215368964461699261711005016829589704065947242071794569836967857198059275976627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21085615266283806190932780437149763626727684941703235285938070285454644005551387785913816489586717215368964461699261711005016829589704065947242071794569836967857198059275976627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G032082P06AtanShifted.hi) = q11EdgeS002G032082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21085615266297622728237457864264580234715432999139747614533050439120649020241398671892279880378629781723211989997019175356924184428817755596249152038981995240132253931745542221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21085615266297622728237457864264580234715432999139747614533050439120649020241398671892279880378629781723211989997019175356924184428817755596249152038981995240132253931745542221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G032082P06AtanShifted.lo) = q11EdgeS002G032082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G032082P06AtanValue_exact : atanI q11EdgeS002G032082P06AtanArgument = q11EdgeS002G032082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G032082P06AtanArgument q11EdgeS002G032082P06AtanMagnitude q11EdgeS002G032082P06AtanPositive q11EdgeS002G032082P06AtanValue
    q11EdgeS002G032082P06AtanMagnitude_exact q11EdgeS002G032082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P06AtanArgument = N3.frac (6988968383349308101041) (990438774350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt7 : (0 : Int) * 990438774350000000000 ≤ (6988968383349308101041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6988968383349308101041 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G032082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G032082P06AtanPositive.lo = N3.frac (21085615266283806190932780437149763626727684941703235285938070285454644005551387785913816489586717215368964461699261711005016829589704065947242071794569836967857198059275976627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb024a41764ca913
  have hBridge10 : q11EdgeS002G032082P06AtanPositive.hi = N3.frac (21085615266297622728237457864264580234715432999139747614533050439120649020241398671892279880378629781723211989997019175356924184428817755596249152038981995240132253931745542221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1dfbd550e50df401
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1572322688541 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21085615266283806190932780437149763626727684941703235285938070285454644005551387785913816489586717215368964461699261711005016829589704065947242071794569836967857198059275976627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10008315380646359665982626702015130560833016729989371419590801629579664441130477555343722279188063413729714079640261119537490308346706839888419426859304156872957197164899991552 rfl
  have hInt13 : (21085615266283806190932780437149763626727684941703235285938070285454644005551387785913816489586717215368964461699261711005016829589704065947242071794569836967857198059275976627 : Int) * 1099511627776 < ((1572322688541 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4736672612621811387491786287344789820326847366411613924636684338009370244774378977127967851693971862156454989012333220323528823764233913120298925667040035127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS002G032082P06AtanPositive.lo) = N3.frac (1572322688541) 1099511627776 := root129_rdn_cert (1572322688541 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1572322688543 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21085615266297622728237457864264580234715432999139747614533050439120649020241398671892279880378629781723211989997019175356924184428817755596249152038981995240132253931745542221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10454770809471894158123821608982960676274764823347205855087103198783291044565838311712227676734337828135477051007615389176794675340822988562365144527450458013317128443444330495 rfl
  have hInt17 : (21085615266297622728237457864264580234715432999139747614533050439120649020241398671892279880378629781723211989997019175356924184428817755596249152038981995240132253931745542221 : Int) * 1099511627776 ≤ (1572322688543 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4290217183796276895350591380376959704885099273053779489140382768805743641339018220759462454147697447750692017644978950684224456770117764446353207998893733986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS002G032082P06AtanPositive.hi) = N3.frac (1572322688543) 1099511627776 := root129_rup_cert (1572322688543 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G032082P06AtanValue.lo = N3.frac (1572322688541) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G032082P06AtanValue.hi = N3.frac (1572322688543) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1572322688541 : Int) * 1099511627776 = (1572322688541 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G032082P06AtanPositive.lo) = q11EdgeS002G032082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1572322688543 : Int) * 1099511627776 = (1572322688543 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G032082P06AtanPositive.hi) = q11EdgeS002G032082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G032082P06 : EV := ⟨⟨((-701662512407 : Rat) / 1099511627776), ((-175415628101 : Rat) / 274877906944)⟩, ⟨((370955932417 : Rat) / 1099511627776), ((185477966209 : Rat) / 549755813888)⟩, ⟨((1572322688541 : Rat) / 1099511627776), ((1572322688543 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G032082P06AtU_exact : edge q11EdgeS002G032082P06U q11EdgeS002G032082Y = q11EdgeS002G032082P06 := by
  refine q11Edge082_exact q11EdgeS002G032082P06U q11EdgeS002G032082Y q11EdgeS002G032082P06LogArgument q11EdgeS002G032082P06AtanArgument q11EdgeS002G032082P06LogValue q11EdgeS002G032082P06AtanValue q11EdgeS002G032082P06
    q11EdgeS002G032082P06LogArgument_exact q11EdgeS002G032082P06AtanArgument_exact q11EdgeS002G032082P06LogValue_exact q11EdgeS002G032082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P06U = N3.frac (6988968383349308101041) (5037412290602236045000) := rfl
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
  have hInt18 : (0 : Int) * 5037412290602236045000 ≤ (6988968383349308101041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6988968383349308101041 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G032082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1007482458120447209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007482458120447208 rfl
  have hInt22 : (0 : Int) * 1007482458120447209 ≤ (198087754870000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198087754870000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G032082P06LogValue.lo = N3.frac (370955932417) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G032082P06LogValue.hi = N3.frac (185477966209) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (370955932417 : Int) * (1099511627776 : Int) = (370955932417 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P06LogValue.lo) = N3.frac (370955932417) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (185477966209 : Int) * (549755813888 : Int) = (185477966209 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P06LogValue.hi) = N3.frac (185477966209) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G032082P06AtanValue.lo = N3.frac (1572322688541) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G032082P06AtanValue.hi = N3.frac (1572322688543) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((370955932417 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-728555695359 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P06LogValue.lo) - (1 : Rat)) = N3.frac (-728555695359) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5538693387418893301183330385920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6988968383349308101041 : Int) * (-728555695359 : Int) * (5538693387418893301183330385920000 : Int) = (-5091852720373121240945457586768719 : Int) * 5037412290602236045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P06LogValue.lo) - (1 : Rat))) = N3.frac (-5091852720373121240945457586768719) (5538693387418893301183330385920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8654208417842020783098953728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (198087754870000000 : Int) * (1572322688541 : Int) * (8654208417842020783098953728 : Int) = (2433264619564445046442734375 : Int) * 1007482458120447209 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G032082Y * q11EdgeS002G032082P06AtanValue.lo) = N3.frac (2433264619564445046442734375) (8654208417842020783098953728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5538693387418893301183330385920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8654208417842020783098953728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5538693387418893301183330385920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5091852720373121240945457586768719 : Int) * 8654208417842020783098953728 + (2433264619564445046442734375 : Int) * 5538693387418893301183330385920000) * (5538693387418893301183330385920000 : Int) = (-3534563363851876411222107586768719 : Int) * 5538693387418893301183330385920000 * 8654208417842020783098953728 := rfl
  have hBridge57 : ((q11EdgeS002G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P06AtanValue.lo)) = N3.frac (-3534563363851876411222107586768719) (5538693387418893301183330385920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((185477966209 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-364277847679 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P06LogValue.hi) - (1 : Rat)) = N3.frac (-364277847679) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2769346693709446650591665192960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6988968383349308101041 : Int) * (-364277847679 : Int) * (2769346693709446650591665192960000 : Int) = (-2545926360183066136281054139333839 : Int) * 5037412290602236045000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P06LogValue.hi) - (1 : Rat))) = N3.frac (-2545926360183066136281054139333839) (2769346693709446650591665192960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8654208417842020783098953728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (198087754870000000 : Int) * (1572322688543 : Int) * (8654208417842020783098953728 : Int) = (2433264619567540167612578125 : Int) * 1007482458120447209 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G032082Y * q11EdgeS002G032082P06AtanValue.hi) = N3.frac (2433264619567540167612578125) (8654208417842020783098953728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2769346693709446650591665192960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8654208417842020783098953728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2769346693709446650591665192960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2545926360183066136281054139333839 : Int) * 8654208417842020783098953728 + (2433264619567540167612578125 : Int) * 2769346693709446650591665192960000) * (2769346693709446650591665192960000 : Int) = (-1767281681921453282645029139333839 : Int) * 2769346693709446650591665192960000 * 8654208417842020783098953728 := rfl
  have hBridge77 : ((q11EdgeS002G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P06AtanValue.hi)) = N3.frac (-1767281681921453282645029139333839) (2769346693709446650591665192960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5538693387418893301183330385920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-701662512407 : Int) * 5538693387418893301183330385920000 ≤ (-3534563363851876411222107586768719 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2187288392961078486698710381101056 rfl
  have hInt80 : (-3534563363851876411222107586768719 : Int) * 1099511627776 < ((-701662512407 : Int)+1) * 5538693387418893301183330385920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3351404994457814814484620004818943 rfl
  have hBridge81 : (rdn ((q11EdgeS002G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P06AtanValue.lo))) = N3.frac (-701662512407) 1099511627776 := root129_rdn_cert (-701662512407 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2769346693709446650591665192960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-701662512404 : Int)-1) * 2769346693709446650591665192960000 < (-1767281681921453282645029139333839 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 486175759885379261001091499687935 rfl
  have hInt84 : (-1767281681921453282645029139333839 : Int) * 1099511627776 ≤ (-701662512404 : Int) * 2769346693709446650591665192960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2283170933824067389590573693272064 rfl
  have hBridge85 : (rup ((q11EdgeS002G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P06AtanValue.hi))) = N3.frac (-701662512404) 1099511627776 := root129_rup_cert (-701662512404 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G032082P06.g.lo = N3.frac (-701662512407) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-701662512407 : Int) * 1099511627776 = (-701662512407 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P06AtanValue.lo))) = q11EdgeS002G032082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G032082P06.g.hi = N3.frac (-175415628101) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-701662512404 : Int) * 274877906944 = (-175415628101 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P06AtanValue.hi))) = q11EdgeS002G032082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G032082P06.l.lo = N3.frac (370955932417) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (370955932417 : Int) * 1099511627776 = (370955932417 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P06LogValue.lo) = q11EdgeS002G032082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G032082P06.l.hi = N3.frac (185477966209) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (185477966209 : Int) * 549755813888 = (185477966209 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P06LogValue.hi) = q11EdgeS002G032082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G032082P06.a.lo = N3.frac (1572322688541) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1572322688541 : Int) * 1099511627776 = (1572322688541 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G032082P06AtanValue.lo = q11EdgeS002G032082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G032082P06.a.hi = N3.frac (1572322688543) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1572322688543 : Int) * 1099511627776 = (1572322688543 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G032082P06AtanValue.hi = q11EdgeS002G032082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G032082P06_exact : edge (q11EdgeS002G032082X - pinnedEdge 6) q11EdgeS002G032082Y = q11EdgeS002G032082P06 := by
  rw [q11EdgeS002G032082P06U_exact]
  exact q11EdgeS002G032082P06AtU_exact

end Li2Lean.P0.Q11Data
end
