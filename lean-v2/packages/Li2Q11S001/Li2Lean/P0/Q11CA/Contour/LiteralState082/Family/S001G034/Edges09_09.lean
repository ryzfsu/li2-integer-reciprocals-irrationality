/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G034.Coordinates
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
def q11EdgeS001G034082F00U : Rat := ((581508922377513258429 : Rat) / 200654437900266605000)
def q11EdgeS001G034082F00LogArgument : Rat := ((338839014363214360698126667365680939548041 : Rat) / 40262203449071947362832730078226025000000)
def q11EdgeS001G034082F00AtanArgument : Rat := ((27690901065595869449 : Rat) / 1247571390000000000)
theorem q11EdgeS001G034082F00U_exact : q11EdgeS001G034082X + frequencyEdge 0 = q11EdgeS001G034082F00U := by
  have hBridge1 : q11EdgeS001G034082X = N3.frac (481181703427379955929) (200654437900266605000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481181703427379955929 : Int) * 2 + (1 : Int) * 200654437900266605000) * (200654437900266605000 : Int) = (581508922377513258429 : Int) * 200654437900266605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G034082X + frequencyEdge 0) = N3.frac (581508922377513258429) (200654437900266605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G034082F00U = N3.frac (581508922377513258429) (200654437900266605000) := rfl
  have hInt9 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (581508922377513258429 : Int) * 200654437900266605000 = (581508922377513258429 : Int) * 200654437900266605000 := rfl
  have hBridge12 : (q11EdgeS001G034082X + frequencyEdge 0) = q11EdgeS001G034082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G034082F00LogArgument_exact : q11EdgeS001G034082F00U ^ 2 + q11EdgeS001G034082Y ^ 2 = q11EdgeS001G034082F00LogArgument := by
  have hBridge1 : q11EdgeS001G034082F00U = N3.frac (581508922377513258429) (200654437900266605000) := rfl
  have hInt2 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (581508922377513258429 : Int) * (581508922377513258429 : Int) * (40262203449071947362832730078226025000000 : Int) = (338152626804656740042026667365680939548041 : Int) * 200654437900266605000 * 200654437900266605000 := rfl
  have hBridge6 : (q11EdgeS001G034082F00U * q11EdgeS001G034082F00U) = N3.frac (338152626804656740042026667365680939548041) (40262203449071947362832730078226025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F00U ^ 2) = (q11EdgeS001G034082F00U * q11EdgeS001G034082F00U) := pow_two q11EdgeS001G034082F00U
  have hBridge8 : (q11EdgeS001G034082F00U ^ 2) = N3.frac (338152626804656740042026667365680939548041) (40262203449071947362832730078226025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082Y = N3.frac (5239799838000000) (40130887580053321) := rfl
  have hInt10 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1610488137962877894513309203129041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5239799838000000 : Int) * (5239799838000000 : Int) * (1610488137962877894513309203129041 : Int) = (27455502342304826244000000000000 : Int) * 40130887580053321 * 40130887580053321 := rfl
  have hBridge14 : (q11EdgeS001G034082Y * q11EdgeS001G034082Y) = N3.frac (27455502342304826244000000000000) (1610488137962877894513309203129041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G034082Y ^ 2) = (q11EdgeS001G034082Y * q11EdgeS001G034082Y) := pow_two q11EdgeS001G034082Y
  have hBridge16 : (q11EdgeS001G034082Y ^ 2) = N3.frac (27455502342304826244000000000000) (1610488137962877894513309203129041) := hBridge15.trans hBridge14
  have hInt17 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1610488137962877894513309203129041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((338152626804656740042026667365680939548041 : Int) * 1610488137962877894513309203129041 + (27455502342304826244000000000000 : Int) * 40262203449071947362832730078226025000000) * (40262203449071947362832730078226025000000 : Int) = (338839014363214360698126667365680939548041 : Int) * 40262203449071947362832730078226025000000 * 1610488137962877894513309203129041 := rfl
  have hBridge21 : ((q11EdgeS001G034082F00U ^ 2) + (q11EdgeS001G034082Y ^ 2)) = N3.frac (338839014363214360698126667365680939548041) (40262203449071947362832730078226025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G034082F00LogArgument = N3.frac (338839014363214360698126667365680939548041) (40262203449071947362832730078226025000000) := rfl
  have hInt23 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (338839014363214360698126667365680939548041 : Int) * 40262203449071947362832730078226025000000 = (338839014363214360698126667365680939548041 : Int) * 40262203449071947362832730078226025000000 := rfl
  have hBridge26 : ((q11EdgeS001G034082F00U ^ 2) + (q11EdgeS001G034082Y ^ 2)) = q11EdgeS001G034082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G034082F00AtanArgument_exact : q11EdgeS001G034082F00U / q11EdgeS001G034082Y = q11EdgeS001G034082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G034082F00U = N3.frac (581508922377513258429) (200654437900266605000) := rfl
  have hBridge2 : q11EdgeS001G034082Y = N3.frac (5239799838000000) (40130887580053321) := rfl
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1247571390000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5239799838000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (581508922377513258429 : Int) * 40130887580053321 * (1247571390000000000 : Int) = (27690901065595869449 : Int) * 200654437900266605000 * (5239799838000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G034082F00U / q11EdgeS001G034082Y) = N3.frac (27690901065595869449) (1247571390000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G034082F00AtanArgument = N3.frac (27690901065595869449) (1247571390000000000) := rfl
  have hInt10 : (1247571390000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1247571390000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27690901065595869449 : Int) * 1247571390000000000 = (27690901065595869449 : Int) * 1247571390000000000 := rfl
  have hBridge13 : (q11EdgeS001G034082F00U / q11EdgeS001G034082Y) = q11EdgeS001G034082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G034082F00LogK : Int := 3
def q11EdgeS001G034082F00LogDown : Rat := ((1156659982319 : Rat) / 1099511627776)
def q11EdgeS001G034082F00LogUp : Rat := ((72291248895 : Rat) / 68719476736)
def q11EdgeS001G034082F00LogY : Rat := ((57148354543 : Rat) / 2256171610095)
theorem q11EdgeS001G034082F00LogK_exact : logRed q11EdgeS001G034082F00LogArgument = q11EdgeS001G034082F00LogK := by
  have hBridge1 : q11EdgeS001G034082F00LogArgument = N3.frac (338839014363214360698126667365680939548041) (40262203449071947362832730078226025000000) := rfl
  have hInt2 : (40262203449071947362832730078226025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-17299170734544098849868328961140863010439 : Int) * 338839014363214360698126667365680939548041 + (145586516853413728991151466216564545797173 : Int) * 40262203449071947362832730078226025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G034082F00LogArgument.num = (338839014363214360698126667365680939548041 : Int) ∧ q11EdgeS001G034082F00LogArgument.den = (40262203449071947362832730078226025000000 : Nat) := N3.canonical hInt2 (-17299170734544098849868328961140863010439) (145586516853413728991151466216564545797173) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 338839014363214360698126667365680939548041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (338839014363214360698126667365680939548041 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 338839014363214360698126667365680939548041 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40262203449071947362832730078226025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40262203449071947362832730078226025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40262203449071947362832730078226025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (322097627592575578902661840625808200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (338839014363214360698126667365680939548041 : Int) * 1 * (322097627592575578902661840625808200000000 : Int) = (338839014363214360698126667365680939548041 : Int) * 40262203449071947362832730078226025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G034082F00LogArgument / pow2z (3 : Int)) = N3.frac (338839014363214360698126667365680939548041) (322097627592575578902661840625808200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (322097627592575578902661840625808200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322097627592575578902661840625808199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (338839014363214360698126667365680939548041 : Int) * 3 ≤ (4 : Int) * 322097627592575578902661840625808200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 271873467280659233516267360406189981355877 rfl
  have hBridge42 : (q11EdgeS001G034082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (322097627592575578902661840625808200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322097627592575578902661840625808199999999 rfl
  have hInt45 : (2 : Int) * 322097627592575578902661840625808200000000 ≤ (338839014363214360698126667365680939548041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 372321787904491924289056320845426418644123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G034082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G034082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G034082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 338839014363214360698126667365680939548041 : Int) - (Nat.log2 40262203449071947362832730078226025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G034082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G034082F00LogDown_exact : rdn (q11EdgeS001G034082F00LogArgument / pow2z q11EdgeS001G034082F00LogK) = q11EdgeS001G034082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G034082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G034082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G034082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F00LogArgument = N3.frac (338839014363214360698126667365680939548041) (40262203449071947362832730078226025000000) := rfl
  have hInt10 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (322097627592575578902661840625808200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (338839014363214360698126667365680939548041 : Int) * 1 * (322097627592575578902661840625808200000000 : Int) = (338839014363214360698126667365680939548041 : Int) * 40262203449071947362832730078226025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F00LogArgument / pow2z q11EdgeS001G034082F00LogK) = N3.frac (338839014363214360698126667365680939548041) (322097627592575578902661840625808200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (322097627592575578902661840625808200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1156659982319 : Int) * 322097627592575578902661840625808200000000 ≤ (338839014363214360698126667365680939548041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 292950197592417788790639174038397861986816 rfl
  have hInt18 : (338839014363214360698126667365680939548041 : Int) * 1099511627776 < ((1156659982319 : Int)+1) * 322097627592575578902661840625808200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29147430000157790112022666587410338013183 rfl
  have hBridge19 : (rdn (q11EdgeS001G034082F00LogArgument / pow2z q11EdgeS001G034082F00LogK)) = N3.frac (1156659982319) 1099511627776 := root129_rdn_cert (1156659982319 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G034082F00LogDown = N3.frac (1156659982319) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1156659982319 : Int) * 1099511627776 = (1156659982319 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G034082F00LogArgument / pow2z q11EdgeS001G034082F00LogK)) = q11EdgeS001G034082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G034082F00LogUp_exact : rup (q11EdgeS001G034082F00LogArgument / pow2z q11EdgeS001G034082F00LogK) = q11EdgeS001G034082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G034082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G034082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G034082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F00LogArgument = N3.frac (338839014363214360698126667365680939548041) (40262203449071947362832730078226025000000) := rfl
  have hInt10 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (322097627592575578902661840625808200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (338839014363214360698126667365680939548041 : Int) * 1 * (322097627592575578902661840625808200000000 : Int) = (338839014363214360698126667365680939548041 : Int) * 40262203449071947362832730078226025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F00LogArgument / pow2z q11EdgeS001G034082F00LogK) = N3.frac (338839014363214360698126667365680939548041) (322097627592575578902661840625808200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (322097627592575578902661840625808200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1156659982320 : Int)-1) * 322097627592575578902661840625808200000000 < (338839014363214360698126667365680939548041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292950197592417788790639174038397861986815 rfl
  have hInt18 : (338839014363214360698126667365680939548041 : Int) * 1099511627776 ≤ (1156659982320 : Int) * 322097627592575578902661840625808200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29147430000157790112022666587410338013184 rfl
  have hBridge19 : (rup (q11EdgeS001G034082F00LogArgument / pow2z q11EdgeS001G034082F00LogK)) = N3.frac (1156659982320) 1099511627776 := root129_rup_cert (1156659982320 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G034082F00LogUp = N3.frac (72291248895) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1156659982320 : Int) * 68719476736 = (72291248895 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G034082F00LogArgument / pow2z q11EdgeS001G034082F00LogK)) = q11EdgeS001G034082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G034082F00LogY_exact : logCoordinate q11EdgeS001G034082F00LogDown = q11EdgeS001G034082F00LogY := by
  have hBridge1 : q11EdgeS001G034082F00LogDown = N3.frac (1156659982319) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1156659982319 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (57148354543 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G034082F00LogDown - (1 : Rat)) = N3.frac (57148354543) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1156659982319 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2256171610095 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G034082F00LogDown + (1 : Rat)) = N3.frac (2256171610095) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2256171610095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2256171610095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57148354543 : Int) * 1099511627776 * (2256171610095 : Int) = (57148354543 : Int) * 1099511627776 * (2256171610095 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G034082F00LogDown - (1 : Rat)) / (q11EdgeS001G034082F00LogDown + (1 : Rat))) = N3.frac (57148354543) (2256171610095) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G034082F00LogDown = ((q11EdgeS001G034082F00LogDown - (1 : Rat)) / (q11EdgeS001G034082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G034082F00LogDown = N3.frac (57148354543) (2256171610095) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G034082F00LogY = N3.frac (57148354543) (2256171610095) := rfl
  have hInt23 : (2256171610095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2256171610095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57148354543 : Int) * 2256171610095 = (57148354543 : Int) * 2256171610095 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G034082F00LogDown = q11EdgeS001G034082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G034082F00LogH0 : Rat := ((37601649152425570223599254643602920991749273748112313115630018672276294809173688856484066423048555045915648912615297732254724 : Rat) / 37593606058098179912325979645911012087148191213053136230881969771221083265578893677733730370442570938768914895517732529296875)
def q11EdgeS001G034082F00LogH1 : Rat := ((2462723764740856407076736978757414862457308755950519870418651171465504413186072290942523817265131001 : Rat) / 7385326942746468727814749717021449640493665151071844832992405786730524503500115960212474803691796875)
def q11EdgeS001G034082F00LogH2 : Rat := ((290305019865044751352122541726548936120593101869000928685786478629087317024 : Rat) / 1450859860768998466383065060216909512379054072505531062187038009210198296875)
def q11EdgeS001G034082F00LogH3 : Rat := ((285166159805225299224945353805953373392545338908407 : Rat) / 1995166965980628560660465256723901693241871386698125)
def q11EdgeS001G034082F00LogH4 : Rat := ((6224756342892007069294324 : Rat) / 55993413676185311764999275)
def q11EdgeS001G034082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G034082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G034082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G034082F00LogP1 : Rat := ((3265934426972428738849 : Rat) / 5090310334198664705909025)
def q11EdgeS001G034082F00LogP2 : Rat := ((10666327681283726467023043083487456641844801 : Rat) / 25911259298449721567019029308102619392751576450625)
def q11EdgeS001G034082F00LogP3 : Rat := ((34835526783673521717478822691317176958881187413958934517217374049 : Rat) / 131896350978999860580278641837900864761732188409593732926094364473654390625)
def q11EdgeS001G034082F00LogP4 : Rat := ((113770546204519476699160936920605083544726902831782191397047610022801576597260570729601 : Rat) / 671393358431497157074068156092859058226696831915622257544764162430047682136374178201134073062890625)
def q11EdgeS001G034082F00LogP5 : Rat := ((371567143624797544503117307554041082365518945760051410422170547509778858812551744502454812726845864222969249 : Rat) / 3417600550736198173847816331446455644286199201186648748261997251929189387779899425248520942767506448978992263228884775390625)
def q11EdgeS001G034082F00LogP6 : Rat := ((1213513926296035296745785005701290942049730470951215158896484813557690346827032316446895536992065844886094208720419550143178654401 : Rat) / 17396647401575517480535996698957850025145671421943760228028452603345536502013340504370562380658150676467173368691281978420944507682356758340087890625)
theorem q11EdgeS001G034082F00LogH6_exact : hsum (q11EdgeS001G034082F00LogY ^ 2) 6 0 = q11EdgeS001G034082F00LogH6 := by
  have hBridge1 : q11EdgeS001G034082F00LogY = N3.frac (57148354543) (2256171610095) := rfl
  have hInt2 : (2256171610095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256171610095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5090310334198664705909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57148354543 : Int) * (57148354543 : Int) * (5090310334198664705909025 : Int) = (3265934426972428738849 : Int) * 2256171610095 * 2256171610095 := rfl
  have hBridge6 : (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogY) = N3.frac (3265934426972428738849) (5090310334198664705909025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F00LogY ^ 2) = (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogY) := pow_two q11EdgeS001G034082F00LogY
  have hBridge8 : (q11EdgeS001G034082F00LogY ^ 2) = N3.frac (3265934426972428738849) (5090310334198664705909025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G034082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G034082F00LogH5_exact : hsum (q11EdgeS001G034082F00LogY ^ 2) 5 1 = q11EdgeS001G034082F00LogH5 := by
  have hBridge1 : q11EdgeS001G034082F00LogY = N3.frac (57148354543) (2256171610095) := rfl
  have hInt2 : (2256171610095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256171610095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5090310334198664705909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57148354543 : Int) * (57148354543 : Int) * (5090310334198664705909025 : Int) = (3265934426972428738849 : Int) * 2256171610095 * 2256171610095 := rfl
  have hBridge6 : (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogY) = N3.frac (3265934426972428738849) (5090310334198664705909025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F00LogY ^ 2) = (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogY) := pow_two q11EdgeS001G034082F00LogY
  have hBridge8 : (q11EdgeS001G034082F00LogY ^ 2) = N3.frac (3265934426972428738849) (5090310334198664705909025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5090310334198664705909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3265934426972428738849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5090310334198664705909025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G034082F00LogY ^ 2) * q11EdgeS001G034082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G034082F00LogY ^ 2) * q11EdgeS001G034082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G034082F00LogY ^ 2) * q11EdgeS001G034082F00LogH6)) = q11EdgeS001G034082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082F00LogY ^ 2) 5 0 q11EdgeS001G034082F00LogH6 q11EdgeS001G034082F00LogH5 q11EdgeS001G034082F00LogH6_exact hBridge32
theorem q11EdgeS001G034082F00LogH4_exact : hsum (q11EdgeS001G034082F00LogY ^ 2) 4 2 = q11EdgeS001G034082F00LogH4 := by
  have hBridge1 : q11EdgeS001G034082F00LogY = N3.frac (57148354543) (2256171610095) := rfl
  have hInt2 : (2256171610095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256171610095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5090310334198664705909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57148354543 : Int) * (57148354543 : Int) * (5090310334198664705909025 : Int) = (3265934426972428738849 : Int) * 2256171610095 * 2256171610095 := rfl
  have hBridge6 : (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogY) = N3.frac (3265934426972428738849) (5090310334198664705909025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F00LogY ^ 2) = (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogY) := pow_two q11EdgeS001G034082F00LogY
  have hBridge8 : (q11EdgeS001G034082F00LogY ^ 2) = N3.frac (3265934426972428738849) (5090310334198664705909025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F00LogH4 = N3.frac (6224756342892007069294324) (55993413676185311764999275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5090310334198664705909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55993413676185311764999275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3265934426972428738849 : Int) * (1 : Int) * (55993413676185311764999275 : Int) = (3265934426972428738849 : Int) * 5090310334198664705909025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G034082F00LogY ^ 2) * q11EdgeS001G034082F00LogH5) = N3.frac (3265934426972428738849) (55993413676185311764999275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55993413676185311764999275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55993413676185311764999275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55993413676185311764999275 + (3265934426972428738849 : Int) * 9) * (55993413676185311764999275 : Int) = (6224756342892007069294324 : Int) * 9 * 55993413676185311764999275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G034082F00LogY ^ 2) * q11EdgeS001G034082F00LogH5)) = N3.frac (6224756342892007069294324) (55993413676185311764999275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55993413676185311764999275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55993413676185311764999275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6224756342892007069294324 : Int) * 55993413676185311764999275 = (6224756342892007069294324 : Int) * 55993413676185311764999275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G034082F00LogY ^ 2) * q11EdgeS001G034082F00LogH5)) = q11EdgeS001G034082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082F00LogY ^ 2) 4 1 q11EdgeS001G034082F00LogH5 q11EdgeS001G034082F00LogH4 q11EdgeS001G034082F00LogH5_exact hBridge32
theorem q11EdgeS001G034082F00LogH3_exact : hsum (q11EdgeS001G034082F00LogY ^ 2) 3 3 = q11EdgeS001G034082F00LogH3 := by
  have hBridge1 : q11EdgeS001G034082F00LogY = N3.frac (57148354543) (2256171610095) := rfl
  have hInt2 : (2256171610095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256171610095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5090310334198664705909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57148354543 : Int) * (57148354543 : Int) * (5090310334198664705909025 : Int) = (3265934426972428738849 : Int) * 2256171610095 * 2256171610095 := rfl
  have hBridge6 : (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogY) = N3.frac (3265934426972428738849) (5090310334198664705909025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F00LogY ^ 2) = (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogY) := pow_two q11EdgeS001G034082F00LogY
  have hBridge8 : (q11EdgeS001G034082F00LogY ^ 2) = N3.frac (3265934426972428738849) (5090310334198664705909025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F00LogH3 = N3.frac (285166159805225299224945353805953373392545338908407) (1995166965980628560660465256723901693241871386698125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082F00LogH4 = N3.frac (6224756342892007069294324) (55993413676185311764999275) := rfl
  have hInt19 : (5090310334198664705909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55993413676185311764999275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (285023852282946937237209322389128813320267340956875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3265934426972428738849 : Int) * (6224756342892007069294324 : Int) * (285023852282946937237209322389128813320267340956875 : Int) = (20329646039765998248004488117794296039713993076 : Int) * 5090310334198664705909025 * 55993413676185311764999275 := rfl
  have hBridge23 : ((q11EdgeS001G034082F00LogY ^ 2) * q11EdgeS001G034082F00LogH4) = N3.frac (20329646039765998248004488117794296039713993076) (285023852282946937237209322389128813320267340956875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (285023852282946937237209322389128813320267340956875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1995166965980628560660465256723901693241871386698125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 285023852282946937237209322389128813320267340956875 + (20329646039765998248004488117794296039713993076 : Int) * 7) * (1995166965980628560660465256723901693241871386698125 : Int) = (285166159805225299224945353805953373392545338908407 : Int) * 7 * 285023852282946937237209322389128813320267340956875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G034082F00LogY ^ 2) * q11EdgeS001G034082F00LogH4)) = N3.frac (285166159805225299224945353805953373392545338908407) (1995166965980628560660465256723901693241871386698125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1995166965980628560660465256723901693241871386698125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1995166965980628560660465256723901693241871386698125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (285166159805225299224945353805953373392545338908407 : Int) * 1995166965980628560660465256723901693241871386698125 = (285166159805225299224945353805953373392545338908407 : Int) * 1995166965980628560660465256723901693241871386698125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G034082F00LogY ^ 2) * q11EdgeS001G034082F00LogH4)) = q11EdgeS001G034082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082F00LogY ^ 2) 3 2 q11EdgeS001G034082F00LogH4 q11EdgeS001G034082F00LogH3 q11EdgeS001G034082F00LogH4_exact hBridge32
theorem q11EdgeS001G034082F00LogH2_exact : hsum (q11EdgeS001G034082F00LogY ^ 2) 2 4 = q11EdgeS001G034082F00LogH2 := by
  have hBridge1 : q11EdgeS001G034082F00LogY = N3.frac (57148354543) (2256171610095) := rfl
  have hInt2 : (2256171610095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256171610095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5090310334198664705909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57148354543 : Int) * (57148354543 : Int) * (5090310334198664705909025 : Int) = (3265934426972428738849 : Int) * 2256171610095 * 2256171610095 := rfl
  have hBridge6 : (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogY) = N3.frac (3265934426972428738849) (5090310334198664705909025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F00LogY ^ 2) = (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogY) := pow_two q11EdgeS001G034082F00LogY
  have hBridge8 : (q11EdgeS001G034082F00LogY ^ 2) = N3.frac (3265934426972428738849) (5090310334198664705909025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F00LogH2 = N3.frac (290305019865044751352122541726548936120593101869000928685786478629087317024) (1450859860768998466383065060216909512379054072505531062187038009210198296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082F00LogH3 = N3.frac (285166159805225299224945353805953373392545338908407) (1995166965980628560660465256723901693241871386698125) := rfl
  have hInt19 : (5090310334198664705909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1995166965980628560660465256723901693241871386698125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1450859860768998466383065060216909512379054072505531062187038009210198296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3265934426972428738849 : Int) * (285166159805225299224945353805953373392545338908407 : Int) * (1450859860768998466383065060216909512379054072505531062187038009210198296875 : Int) = (133047711245058075509529683167033644782287367894716248378876787047657649 : Int) * 5090310334198664705909025 * 1995166965980628560660465256723901693241871386698125 := rfl
  have hBridge23 : ((q11EdgeS001G034082F00LogY ^ 2) * q11EdgeS001G034082F00LogH3) = N3.frac (133047711245058075509529683167033644782287367894716248378876787047657649) (1450859860768998466383065060216909512379054072505531062187038009210198296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1450859860768998466383065060216909512379054072505531062187038009210198296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1450859860768998466383065060216909512379054072505531062187038009210198296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1450859860768998466383065060216909512379054072505531062187038009210198296875 + (133047711245058075509529683167033644782287367894716248378876787047657649 : Int) * 5) * (1450859860768998466383065060216909512379054072505531062187038009210198296875 : Int) = (290305019865044751352122541726548936120593101869000928685786478629087317024 : Int) * 5 * 1450859860768998466383065060216909512379054072505531062187038009210198296875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G034082F00LogY ^ 2) * q11EdgeS001G034082F00LogH3)) = N3.frac (290305019865044751352122541726548936120593101869000928685786478629087317024) (1450859860768998466383065060216909512379054072505531062187038009210198296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1450859860768998466383065060216909512379054072505531062187038009210198296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1450859860768998466383065060216909512379054072505531062187038009210198296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (290305019865044751352122541726548936120593101869000928685786478629087317024 : Int) * 1450859860768998466383065060216909512379054072505531062187038009210198296875 = (290305019865044751352122541726548936120593101869000928685786478629087317024 : Int) * 1450859860768998466383065060216909512379054072505531062187038009210198296875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G034082F00LogY ^ 2) * q11EdgeS001G034082F00LogH3)) = q11EdgeS001G034082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082F00LogY ^ 2) 2 3 q11EdgeS001G034082F00LogH3 q11EdgeS001G034082F00LogH2 q11EdgeS001G034082F00LogH3_exact hBridge32
theorem q11EdgeS001G034082F00LogH1_exact : hsum (q11EdgeS001G034082F00LogY ^ 2) 1 5 = q11EdgeS001G034082F00LogH1 := by
  have hBridge1 : q11EdgeS001G034082F00LogY = N3.frac (57148354543) (2256171610095) := rfl
  have hInt2 : (2256171610095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256171610095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5090310334198664705909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57148354543 : Int) * (57148354543 : Int) * (5090310334198664705909025 : Int) = (3265934426972428738849 : Int) * 2256171610095 * 2256171610095 := rfl
  have hBridge6 : (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogY) = N3.frac (3265934426972428738849) (5090310334198664705909025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F00LogY ^ 2) = (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogY) := pow_two q11EdgeS001G034082F00LogY
  have hBridge8 : (q11EdgeS001G034082F00LogY ^ 2) = N3.frac (3265934426972428738849) (5090310334198664705909025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F00LogH1 = N3.frac (2462723764740856407076736978757414862457308755950519870418651171465504413186072290942523817265131001) (7385326942746468727814749717021449640493665151071844832992405786730524503500115960212474803691796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082F00LogH2 = N3.frac (290305019865044751352122541726548936120593101869000928685786478629087317024) (1450859860768998466383065060216909512379054072505531062187038009210198296875) := rfl
  have hInt19 : (5090310334198664705909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1450859860768998466383065060216909512379054072505531062187038009210198296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7385326942746468727814749717021449640493665151071844832992405786730524503500115960212474803691796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3265934426972428738849 : Int) * (290305019865044751352122541726548936120593101869000928685786478629087317024 : Int) * (7385326942746468727814749717021449640493665151071844832992405786730524503500115960212474803691796875 : Int) = (948117158700164471820406416931648959420372259904926087849242555329578686033637538365549367865376 : Int) * 5090310334198664705909025 * 1450859860768998466383065060216909512379054072505531062187038009210198296875 := rfl
  have hBridge23 : ((q11EdgeS001G034082F00LogY ^ 2) * q11EdgeS001G034082F00LogH2) = N3.frac (948117158700164471820406416931648959420372259904926087849242555329578686033637538365549367865376) (7385326942746468727814749717021449640493665151071844832992405786730524503500115960212474803691796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7385326942746468727814749717021449640493665151071844832992405786730524503500115960212474803691796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7385326942746468727814749717021449640493665151071844832992405786730524503500115960212474803691796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7385326942746468727814749717021449640493665151071844832992405786730524503500115960212474803691796875 + (948117158700164471820406416931648959420372259904926087849242555329578686033637538365549367865376 : Int) * 3) * (7385326942746468727814749717021449640493665151071844832992405786730524503500115960212474803691796875 : Int) = (2462723764740856407076736978757414862457308755950519870418651171465504413186072290942523817265131001 : Int) * 3 * 7385326942746468727814749717021449640493665151071844832992405786730524503500115960212474803691796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G034082F00LogY ^ 2) * q11EdgeS001G034082F00LogH2)) = N3.frac (2462723764740856407076736978757414862457308755950519870418651171465504413186072290942523817265131001) (7385326942746468727814749717021449640493665151071844832992405786730524503500115960212474803691796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7385326942746468727814749717021449640493665151071844832992405786730524503500115960212474803691796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7385326942746468727814749717021449640493665151071844832992405786730524503500115960212474803691796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2462723764740856407076736978757414862457308755950519870418651171465504413186072290942523817265131001 : Int) * 7385326942746468727814749717021449640493665151071844832992405786730524503500115960212474803691796875 = (2462723764740856407076736978757414862457308755950519870418651171465504413186072290942523817265131001 : Int) * 7385326942746468727814749717021449640493665151071844832992405786730524503500115960212474803691796875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G034082F00LogY ^ 2) * q11EdgeS001G034082F00LogH2)) = q11EdgeS001G034082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082F00LogY ^ 2) 1 4 q11EdgeS001G034082F00LogH2 q11EdgeS001G034082F00LogH1 q11EdgeS001G034082F00LogH2_exact hBridge32
theorem q11EdgeS001G034082F00LogH0_exact : hsum (q11EdgeS001G034082F00LogY ^ 2) 0 6 = q11EdgeS001G034082F00LogH0 := by
  have hBridge1 : q11EdgeS001G034082F00LogY = N3.frac (57148354543) (2256171610095) := rfl
  have hInt2 : (2256171610095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256171610095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5090310334198664705909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57148354543 : Int) * (57148354543 : Int) * (5090310334198664705909025 : Int) = (3265934426972428738849 : Int) * 2256171610095 * 2256171610095 := rfl
  have hBridge6 : (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogY) = N3.frac (3265934426972428738849) (5090310334198664705909025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F00LogY ^ 2) = (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogY) := pow_two q11EdgeS001G034082F00LogY
  have hBridge8 : (q11EdgeS001G034082F00LogY ^ 2) = N3.frac (3265934426972428738849) (5090310334198664705909025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F00LogH0 = N3.frac (37601649152425570223599254643602920991749273748112313115630018672276294809173688856484066423048555045915648912615297732254724) (37593606058098179912325979645911012087148191213053136230881969771221083265578893677733730370442570938768914895517732529296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082F00LogH1 = N3.frac (2462723764740856407076736978757414862457308755950519870418651171465504413186072290942523817265131001) (7385326942746468727814749717021449640493665151071844832992405786730524503500115960212474803691796875) := rfl
  have hInt19 : (5090310334198664705909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7385326942746468727814749717021449640493665151071844832992405786730524503500115960212474803691796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37593606058098179912325979645911012087148191213053136230881969771221083265578893677733730370442570938768914895517732529296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3265934426972428738849 : Int) * (2462723764740856407076736978757414862457308755950519870418651171465504413186072290942523817265131001 : Int) * (37593606058098179912325979645911012087148191213053136230881969771221083265578893677733730370442570938768914895517732529296875 : Int) = (8043094327390311273274997691908904601082535059176884748048901055211543594795178750336052605984107146734017097565202957849 : Int) * 5090310334198664705909025 * 7385326942746468727814749717021449640493665151071844832992405786730524503500115960212474803691796875 := rfl
  have hBridge23 : ((q11EdgeS001G034082F00LogY ^ 2) * q11EdgeS001G034082F00LogH1) = N3.frac (8043094327390311273274997691908904601082535059176884748048901055211543594795178750336052605984107146734017097565202957849) (37593606058098179912325979645911012087148191213053136230881969771221083265578893677733730370442570938768914895517732529296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37593606058098179912325979645911012087148191213053136230881969771221083265578893677733730370442570938768914895517732529296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37593606058098179912325979645911012087148191213053136230881969771221083265578893677733730370442570938768914895517732529296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37593606058098179912325979645911012087148191213053136230881969771221083265578893677733730370442570938768914895517732529296875 + (8043094327390311273274997691908904601082535059176884748048901055211543594795178750336052605984107146734017097565202957849 : Int) * 1) * (37593606058098179912325979645911012087148191213053136230881969771221083265578893677733730370442570938768914895517732529296875 : Int) = (37601649152425570223599254643602920991749273748112313115630018672276294809173688856484066423048555045915648912615297732254724 : Int) * 1 * 37593606058098179912325979645911012087148191213053136230881969771221083265578893677733730370442570938768914895517732529296875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G034082F00LogY ^ 2) * q11EdgeS001G034082F00LogH1)) = N3.frac (37601649152425570223599254643602920991749273748112313115630018672276294809173688856484066423048555045915648912615297732254724) (37593606058098179912325979645911012087148191213053136230881969771221083265578893677733730370442570938768914895517732529296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37593606058098179912325979645911012087148191213053136230881969771221083265578893677733730370442570938768914895517732529296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37593606058098179912325979645911012087148191213053136230881969771221083265578893677733730370442570938768914895517732529296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37601649152425570223599254643602920991749273748112313115630018672276294809173688856484066423048555045915648912615297732254724 : Int) * 37593606058098179912325979645911012087148191213053136230881969771221083265578893677733730370442570938768914895517732529296875 = (37601649152425570223599254643602920991749273748112313115630018672276294809173688856484066423048555045915648912615297732254724 : Int) * 37593606058098179912325979645911012087148191213053136230881969771221083265578893677733730370442570938768914895517732529296875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G034082F00LogY ^ 2) * q11EdgeS001G034082F00LogH1)) = q11EdgeS001G034082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082F00LogY ^ 2) 0 5 q11EdgeS001G034082F00LogH1 q11EdgeS001G034082F00LogH0 q11EdgeS001G034082F00LogH1_exact hBridge32
theorem q11EdgeS001G034082F00LogP0_exact : (q11EdgeS001G034082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G034082F00LogP0 := by
  have hBridge1 : q11EdgeS001G034082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G034082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G034082F00LogP1_exact : (q11EdgeS001G034082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G034082F00LogP1 := by
  have hBridge1 : q11EdgeS001G034082F00LogP1 = N3.frac (3265934426972428738849) (5090310334198664705909025) := rfl
  have hBridge2 : q11EdgeS001G034082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G034082F00LogY = N3.frac (57148354543) (2256171610095) := rfl
  have hInt4 : (2256171610095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256171610095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5090310334198664705909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57148354543 : Int) * (57148354543 : Int) * (5090310334198664705909025 : Int) = (3265934426972428738849 : Int) * 2256171610095 * 2256171610095 := rfl
  have hBridge8 : (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogY) = N3.frac (3265934426972428738849) (5090310334198664705909025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F00LogY ^ 2) = (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogY) := pow_two q11EdgeS001G034082F00LogY
  have hBridge10 : (q11EdgeS001G034082F00LogY ^ 2) = N3.frac (3265934426972428738849) (5090310334198664705909025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5090310334198664705909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5090310334198664705909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3265934426972428738849 : Int) * (5090310334198664705909025 : Int) = (3265934426972428738849 : Int) * 1 * 5090310334198664705909025 := rfl
  have hBridge15 : (q11EdgeS001G034082F00LogP0 * (q11EdgeS001G034082F00LogY ^ 2)) = N3.frac (3265934426972428738849) (5090310334198664705909025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5090310334198664705909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5090310334198664705909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3265934426972428738849 : Int) * 5090310334198664705909025 = (3265934426972428738849 : Int) * 5090310334198664705909025 := rfl
  have hBridge19 : (q11EdgeS001G034082F00LogP0 * (q11EdgeS001G034082F00LogY ^ 2)) = q11EdgeS001G034082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F00LogY ^ 2) 0 q11EdgeS001G034082F00LogP0 q11EdgeS001G034082F00LogP1 q11EdgeS001G034082F00LogP0_exact hBridge19
theorem q11EdgeS001G034082F00LogP2_exact : (q11EdgeS001G034082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G034082F00LogP2 := by
  have hBridge1 : q11EdgeS001G034082F00LogP2 = N3.frac (10666327681283726467023043083487456641844801) (25911259298449721567019029308102619392751576450625) := rfl
  have hBridge2 : q11EdgeS001G034082F00LogP1 = N3.frac (3265934426972428738849) (5090310334198664705909025) := rfl
  have hBridge3 : q11EdgeS001G034082F00LogY = N3.frac (57148354543) (2256171610095) := rfl
  have hInt4 : (2256171610095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256171610095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5090310334198664705909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57148354543 : Int) * (57148354543 : Int) * (5090310334198664705909025 : Int) = (3265934426972428738849 : Int) * 2256171610095 * 2256171610095 := rfl
  have hBridge8 : (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogY) = N3.frac (3265934426972428738849) (5090310334198664705909025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F00LogY ^ 2) = (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogY) := pow_two q11EdgeS001G034082F00LogY
  have hBridge10 : (q11EdgeS001G034082F00LogY ^ 2) = N3.frac (3265934426972428738849) (5090310334198664705909025) := hBridge9.trans hBridge8
  have hInt11 : (5090310334198664705909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5090310334198664705909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25911259298449721567019029308102619392751576450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3265934426972428738849 : Int) * (3265934426972428738849 : Int) * (25911259298449721567019029308102619392751576450625 : Int) = (10666327681283726467023043083487456641844801 : Int) * 5090310334198664705909025 * 5090310334198664705909025 := rfl
  have hBridge15 : (q11EdgeS001G034082F00LogP1 * (q11EdgeS001G034082F00LogY ^ 2)) = N3.frac (10666327681283726467023043083487456641844801) (25911259298449721567019029308102619392751576450625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25911259298449721567019029308102619392751576450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25911259298449721567019029308102619392751576450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10666327681283726467023043083487456641844801 : Int) * 25911259298449721567019029308102619392751576450625 = (10666327681283726467023043083487456641844801 : Int) * 25911259298449721567019029308102619392751576450625 := rfl
  have hBridge19 : (q11EdgeS001G034082F00LogP1 * (q11EdgeS001G034082F00LogY ^ 2)) = q11EdgeS001G034082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F00LogY ^ 2) 1 q11EdgeS001G034082F00LogP1 q11EdgeS001G034082F00LogP2 q11EdgeS001G034082F00LogP1_exact hBridge19
theorem q11EdgeS001G034082F00LogP3_exact : (q11EdgeS001G034082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G034082F00LogP3 := by
  have hBridge1 : q11EdgeS001G034082F00LogP3 = N3.frac (34835526783673521717478822691317176958881187413958934517217374049) (131896350978999860580278641837900864761732188409593732926094364473654390625) := rfl
  have hBridge2 : q11EdgeS001G034082F00LogP2 = N3.frac (10666327681283726467023043083487456641844801) (25911259298449721567019029308102619392751576450625) := rfl
  have hBridge3 : q11EdgeS001G034082F00LogY = N3.frac (57148354543) (2256171610095) := rfl
  have hInt4 : (2256171610095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256171610095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5090310334198664705909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57148354543 : Int) * (57148354543 : Int) * (5090310334198664705909025 : Int) = (3265934426972428738849 : Int) * 2256171610095 * 2256171610095 := rfl
  have hBridge8 : (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogY) = N3.frac (3265934426972428738849) (5090310334198664705909025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F00LogY ^ 2) = (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogY) := pow_two q11EdgeS001G034082F00LogY
  have hBridge10 : (q11EdgeS001G034082F00LogY ^ 2) = N3.frac (3265934426972428738849) (5090310334198664705909025) := hBridge9.trans hBridge8
  have hInt11 : (25911259298449721567019029308102619392751576450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5090310334198664705909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (131896350978999860580278641837900864761732188409593732926094364473654390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10666327681283726467023043083487456641844801 : Int) * (3265934426972428738849 : Int) * (131896350978999860580278641837900864761732188409593732926094364473654390625 : Int) = (34835526783673521717478822691317176958881187413958934517217374049 : Int) * 25911259298449721567019029308102619392751576450625 * 5090310334198664705909025 := rfl
  have hBridge15 : (q11EdgeS001G034082F00LogP2 * (q11EdgeS001G034082F00LogY ^ 2)) = N3.frac (34835526783673521717478822691317176958881187413958934517217374049) (131896350978999860580278641837900864761732188409593732926094364473654390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (131896350978999860580278641837900864761732188409593732926094364473654390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (131896350978999860580278641837900864761732188409593732926094364473654390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34835526783673521717478822691317176958881187413958934517217374049 : Int) * 131896350978999860580278641837900864761732188409593732926094364473654390625 = (34835526783673521717478822691317176958881187413958934517217374049 : Int) * 131896350978999860580278641837900864761732188409593732926094364473654390625 := rfl
  have hBridge19 : (q11EdgeS001G034082F00LogP2 * (q11EdgeS001G034082F00LogY ^ 2)) = q11EdgeS001G034082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F00LogY ^ 2) 2 q11EdgeS001G034082F00LogP2 q11EdgeS001G034082F00LogP3 q11EdgeS001G034082F00LogP2_exact hBridge19
theorem q11EdgeS001G034082F00LogP4_exact : (q11EdgeS001G034082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G034082F00LogP4 := by
  have hBridge1 : q11EdgeS001G034082F00LogP4 = N3.frac (113770546204519476699160936920605083544726902831782191397047610022801576597260570729601) (671393358431497157074068156092859058226696831915622257544764162430047682136374178201134073062890625) := rfl
  have hBridge2 : q11EdgeS001G034082F00LogP3 = N3.frac (34835526783673521717478822691317176958881187413958934517217374049) (131896350978999860580278641837900864761732188409593732926094364473654390625) := rfl
  have hBridge3 : q11EdgeS001G034082F00LogY = N3.frac (57148354543) (2256171610095) := rfl
  have hInt4 : (2256171610095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256171610095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5090310334198664705909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57148354543 : Int) * (57148354543 : Int) * (5090310334198664705909025 : Int) = (3265934426972428738849 : Int) * 2256171610095 * 2256171610095 := rfl
  have hBridge8 : (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogY) = N3.frac (3265934426972428738849) (5090310334198664705909025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F00LogY ^ 2) = (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogY) := pow_two q11EdgeS001G034082F00LogY
  have hBridge10 : (q11EdgeS001G034082F00LogY ^ 2) = N3.frac (3265934426972428738849) (5090310334198664705909025) := hBridge9.trans hBridge8
  have hInt11 : (131896350978999860580278641837900864761732188409593732926094364473654390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5090310334198664705909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (671393358431497157074068156092859058226696831915622257544764162430047682136374178201134073062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34835526783673521717478822691317176958881187413958934517217374049 : Int) * (3265934426972428738849 : Int) * (671393358431497157074068156092859058226696831915622257544764162430047682136374178201134073062890625 : Int) = (113770546204519476699160936920605083544726902831782191397047610022801576597260570729601 : Int) * 131896350978999860580278641837900864761732188409593732926094364473654390625 * 5090310334198664705909025 := rfl
  have hBridge15 : (q11EdgeS001G034082F00LogP3 * (q11EdgeS001G034082F00LogY ^ 2)) = N3.frac (113770546204519476699160936920605083544726902831782191397047610022801576597260570729601) (671393358431497157074068156092859058226696831915622257544764162430047682136374178201134073062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (671393358431497157074068156092859058226696831915622257544764162430047682136374178201134073062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (671393358431497157074068156092859058226696831915622257544764162430047682136374178201134073062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (113770546204519476699160936920605083544726902831782191397047610022801576597260570729601 : Int) * 671393358431497157074068156092859058226696831915622257544764162430047682136374178201134073062890625 = (113770546204519476699160936920605083544726902831782191397047610022801576597260570729601 : Int) * 671393358431497157074068156092859058226696831915622257544764162430047682136374178201134073062890625 := rfl
  have hBridge19 : (q11EdgeS001G034082F00LogP3 * (q11EdgeS001G034082F00LogY ^ 2)) = q11EdgeS001G034082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F00LogY ^ 2) 3 q11EdgeS001G034082F00LogP3 q11EdgeS001G034082F00LogP4 q11EdgeS001G034082F00LogP3_exact hBridge19
theorem q11EdgeS001G034082F00LogP5_exact : (q11EdgeS001G034082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G034082F00LogP5 := by
  have hBridge1 : q11EdgeS001G034082F00LogP5 = N3.frac (371567143624797544503117307554041082365518945760051410422170547509778858812551744502454812726845864222969249) (3417600550736198173847816331446455644286199201186648748261997251929189387779899425248520942767506448978992263228884775390625) := rfl
  have hBridge2 : q11EdgeS001G034082F00LogP4 = N3.frac (113770546204519476699160936920605083544726902831782191397047610022801576597260570729601) (671393358431497157074068156092859058226696831915622257544764162430047682136374178201134073062890625) := rfl
  have hBridge3 : q11EdgeS001G034082F00LogY = N3.frac (57148354543) (2256171610095) := rfl
  have hInt4 : (2256171610095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256171610095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5090310334198664705909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57148354543 : Int) * (57148354543 : Int) * (5090310334198664705909025 : Int) = (3265934426972428738849 : Int) * 2256171610095 * 2256171610095 := rfl
  have hBridge8 : (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogY) = N3.frac (3265934426972428738849) (5090310334198664705909025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F00LogY ^ 2) = (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogY) := pow_two q11EdgeS001G034082F00LogY
  have hBridge10 : (q11EdgeS001G034082F00LogY ^ 2) = N3.frac (3265934426972428738849) (5090310334198664705909025) := hBridge9.trans hBridge8
  have hInt11 : (671393358431497157074068156092859058226696831915622257544764162430047682136374178201134073062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5090310334198664705909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3417600550736198173847816331446455644286199201186648748261997251929189387779899425248520942767506448978992263228884775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (113770546204519476699160936920605083544726902831782191397047610022801576597260570729601 : Int) * (3265934426972428738849 : Int) * (3417600550736198173847816331446455644286199201186648748261997251929189387779899425248520942767506448978992263228884775390625 : Int) = (371567143624797544503117307554041082365518945760051410422170547509778858812551744502454812726845864222969249 : Int) * 671393358431497157074068156092859058226696831915622257544764162430047682136374178201134073062890625 * 5090310334198664705909025 := rfl
  have hBridge15 : (q11EdgeS001G034082F00LogP4 * (q11EdgeS001G034082F00LogY ^ 2)) = N3.frac (371567143624797544503117307554041082365518945760051410422170547509778858812551744502454812726845864222969249) (3417600550736198173847816331446455644286199201186648748261997251929189387779899425248520942767506448978992263228884775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3417600550736198173847816331446455644286199201186648748261997251929189387779899425248520942767506448978992263228884775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3417600550736198173847816331446455644286199201186648748261997251929189387779899425248520942767506448978992263228884775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (371567143624797544503117307554041082365518945760051410422170547509778858812551744502454812726845864222969249 : Int) * 3417600550736198173847816331446455644286199201186648748261997251929189387779899425248520942767506448978992263228884775390625 = (371567143624797544503117307554041082365518945760051410422170547509778858812551744502454812726845864222969249 : Int) * 3417600550736198173847816331446455644286199201186648748261997251929189387779899425248520942767506448978992263228884775390625 := rfl
  have hBridge19 : (q11EdgeS001G034082F00LogP4 * (q11EdgeS001G034082F00LogY ^ 2)) = q11EdgeS001G034082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F00LogY ^ 2) 4 q11EdgeS001G034082F00LogP4 q11EdgeS001G034082F00LogP5 q11EdgeS001G034082F00LogP4_exact hBridge19
theorem q11EdgeS001G034082F00LogP6_exact : (q11EdgeS001G034082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G034082F00LogP6 := by
  have hBridge1 : q11EdgeS001G034082F00LogP6 = N3.frac (1213513926296035296745785005701290942049730470951215158896484813557690346827032316446895536992065844886094208720419550143178654401) (17396647401575517480535996698957850025145671421943760228028452603345536502013340504370562380658150676467173368691281978420944507682356758340087890625) := rfl
  have hBridge2 : q11EdgeS001G034082F00LogP5 = N3.frac (371567143624797544503117307554041082365518945760051410422170547509778858812551744502454812726845864222969249) (3417600550736198173847816331446455644286199201186648748261997251929189387779899425248520942767506448978992263228884775390625) := rfl
  have hBridge3 : q11EdgeS001G034082F00LogY = N3.frac (57148354543) (2256171610095) := rfl
  have hInt4 : (2256171610095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256171610095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5090310334198664705909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57148354543 : Int) * (57148354543 : Int) * (5090310334198664705909025 : Int) = (3265934426972428738849 : Int) * 2256171610095 * 2256171610095 := rfl
  have hBridge8 : (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogY) = N3.frac (3265934426972428738849) (5090310334198664705909025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F00LogY ^ 2) = (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogY) := pow_two q11EdgeS001G034082F00LogY
  have hBridge10 : (q11EdgeS001G034082F00LogY ^ 2) = N3.frac (3265934426972428738849) (5090310334198664705909025) := hBridge9.trans hBridge8
  have hInt11 : (3417600550736198173847816331446455644286199201186648748261997251929189387779899425248520942767506448978992263228884775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5090310334198664705909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17396647401575517480535996698957850025145671421943760228028452603345536502013340504370562380658150676467173368691281978420944507682356758340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (371567143624797544503117307554041082365518945760051410422170547509778858812551744502454812726845864222969249 : Int) * (3265934426972428738849 : Int) * (17396647401575517480535996698957850025145671421943760228028452603345536502013340504370562380658150676467173368691281978420944507682356758340087890625 : Int) = (1213513926296035296745785005701290942049730470951215158896484813557690346827032316446895536992065844886094208720419550143178654401 : Int) * 3417600550736198173847816331446455644286199201186648748261997251929189387779899425248520942767506448978992263228884775390625 * 5090310334198664705909025 := rfl
  have hBridge15 : (q11EdgeS001G034082F00LogP5 * (q11EdgeS001G034082F00LogY ^ 2)) = N3.frac (1213513926296035296745785005701290942049730470951215158896484813557690346827032316446895536992065844886094208720419550143178654401) (17396647401575517480535996698957850025145671421943760228028452603345536502013340504370562380658150676467173368691281978420944507682356758340087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17396647401575517480535996698957850025145671421943760228028452603345536502013340504370562380658150676467173368691281978420944507682356758340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17396647401575517480535996698957850025145671421943760228028452603345536502013340504370562380658150676467173368691281978420944507682356758340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1213513926296035296745785005701290942049730470951215158896484813557690346827032316446895536992065844886094208720419550143178654401 : Int) * 17396647401575517480535996698957850025145671421943760228028452603345536502013340504370562380658150676467173368691281978420944507682356758340087890625 = (1213513926296035296745785005701290942049730470951215158896484813557690346827032316446895536992065844886094208720419550143178654401 : Int) * 17396647401575517480535996698957850025145671421943760228028452603345536502013340504370562380658150676467173368691281978420944507682356758340087890625 := rfl
  have hBridge19 : (q11EdgeS001G034082F00LogP5 * (q11EdgeS001G034082F00LogY ^ 2)) = q11EdgeS001G034082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F00LogY ^ 2) 5 q11EdgeS001G034082F00LogP5 q11EdgeS001G034082F00LogP6 q11EdgeS001G034082F00LogP5_exact hBridge19
def q11EdgeS001G034082F00LogPositive : QI := ⟨((18297522423 : Rat) / 8589934592), ((1171041435073 : Rat) / 549755813888)⟩
theorem q11EdgeS001G034082F00LogPositive_exact : logPos q11EdgeS001G034082F00LogArgument q11EdgeS001G034082F00LogK = q11EdgeS001G034082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G034082F00LogArgument q11EdgeS001G034082F00LogK q11EdgeS001G034082F00LogDown q11EdgeS001G034082F00LogUp q11EdgeS001G034082F00LogY q11EdgeS001G034082F00LogH0 q11EdgeS001G034082F00LogP6 q11EdgeS001G034082F00LogPositive
    q11EdgeS001G034082F00LogDown_exact q11EdgeS001G034082F00LogUp_exact q11EdgeS001G034082F00LogY_exact q11EdgeS001G034082F00LogH0_exact q11EdgeS001G034082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082F00LogDown = N3.frac (1156659982319) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G034082F00LogUp = N3.frac (72291248895) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G034082F00LogY = N3.frac (57148354543) (2256171610095) := rfl
  have hBridge7 : q11EdgeS001G034082F00LogH0 = N3.frac (37601649152425570223599254643602920991749273748112313115630018672276294809173688856484066423048555045915648912615297732254724) (37593606058098179912325979645911012087148191213053136230881969771221083265578893677733730370442570938768914895517732529296875) := rfl
  have hBridge8 : q11EdgeS001G034082F00LogP6 = N3.frac (1213513926296035296745785005701290942049730470951215158896484813557690346827032316446895536992065844886094208720419550143178654401) (17396647401575517480535996698957850025145671421943760228028452603345536502013340504370562380658150676467173368691281978420944507682356758340087890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1156659982319 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1156659982318 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G034082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2256171610095 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2256171610094 rfl
  have hInt15 : (0 : Int) * 2256171610095 ≤ (57148354543 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57148354543 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G034082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2256171610095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37593606058098179912325979645911012087148191213053136230881969771221083265578893677733730370442570938768914895517732529296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (84817626709376516686381491434213246123752141026021025550818353400640990225511193041141326500572016072653518376956271299247287227001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57148354543 : Int) * (37601649152425570223599254643602920991749273748112313115630018672276294809173688856484066423048555045915648912615297732254724 : Int) * (84817626709376516686381491434213246123752141026021025550818353400640990225511193041141326500572016072653518376956271299247287227001953125 : Int) = (2148872377164311935557193989923158835746904673919884946915853261896955820609048499637519672374740650667839148130051460168396853938611132 : Int) * 2256171610095 * 37593606058098179912325979645911012087148191213053136230881969771221083265578893677733730370442570938768914895517732529296875 := rfl
  have hBridge21 : (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogH0) = N3.frac (2148872377164311935557193989923158835746904673919884946915853261896955820609048499637519672374740650667839148130051460168396853938611132) (84817626709376516686381491434213246123752141026021025550818353400640990225511193041141326500572016072653518376956271299247287227001953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (84817626709376516686381491434213246123752141026021025550818353400640990225511193041141326500572016072653518376956271299247287227001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (84817626709376516686381491434213246123752141026021025550818353400640990225511193041141326500572016072653518376956271299247287227001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2148872377164311935557193989923158835746904673919884946915853261896955820609048499637519672374740650667839148130051460168396853938611132 : Int) * (84817626709376516686381491434213246123752141026021025550818353400640990225511193041141326500572016072653518376956271299247287227001953125 : Int) = (4297744754328623871114387979846317671493809347839769893831706523793911641218096999275039344749481301335678296260102920336793707877222264 : Int) * 1 * 84817626709376516686381491434213246123752141026021025550818353400640990225511193041141326500572016072653518376956271299247287227001953125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogH0)) = N3.frac (4297744754328623871114387979846317671493809347839769893831706523793911641218096999275039344749481301335678296260102920336793707877222264) (84817626709376516686381491434213246123752141026021025550818353400640990225511193041141326500572016072653518376956271299247287227001953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2256171610095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17396647401575517480535996698957850025145671421943760228028452603345536502013340504370562380658150676467173368691281978420944507682356758340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (39249821978267633313793717495893337499772445728966681628209578257561493473379032654915211110890136097510055965653714724243639415568349944288360915775218505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57148354543 : Int) * (1213513926296035296745785005701290942049730470951215158896484813557690346827032316446895536992065844886094208720419550143178654401 : Int) * (39249821978267633313793717495893337499772445728966681628209578257561493473379032654915211110890136097510055965653714724243639415568349944288360915775218505859375 : Int) = (69350324102833795913670335646670651109052464091510406357292394761610141124679877916825756179706950681551355290453578815290940154698015293743 : Int) * 2256171610095 * 17396647401575517480535996698957850025145671421943760228028452603345536502013340504370562380658150676467173368691281978420944507682356758340087890625 := rfl
  have hBridge31 : (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogP6) = N3.frac (69350324102833795913670335646670651109052464091510406357292394761610141124679877916825756179706950681551355290453578815290940154698015293743) (39249821978267633313793717495893337499772445728966681628209578257561493473379032654915211110890136097510055965653714724243639415568349944288360915775218505859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2256171610095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2256171610095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5090310334198664705909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (57148354543 : Int) * (57148354543 : Int) * (5090310334198664705909025 : Int) = (3265934426972428738849 : Int) * 2256171610095 * 2256171610095 := rfl
  have hBridge36 : (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogY) = N3.frac (3265934426972428738849) (5090310334198664705909025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G034082F00LogY ^ 2) = (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogY) := pow_two q11EdgeS001G034082F00LogY
  have hBridge38 : (q11EdgeS001G034082F00LogY ^ 2) = N3.frac (3265934426972428738849) (5090310334198664705909025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5090310334198664705909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5090310334198664705909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5090310334198664705909025 - (3265934426972428738849 : Int) * 1) * (5090310334198664705909025 : Int) = (5087044399771692277170176 : Int) * 1 * 5090310334198664705909025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G034082F00LogY ^ 2)) = N3.frac (5087044399771692277170176) (5090310334198664705909025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39249821978267633313793717495893337499772445728966681628209578257561493473379032654915211110890136097510055965653714724243639415568349944288360915775218505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5090310334198664705909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (39224639359441792499192337402965277889507951105616978013534301849233063702706169507882974431062422033775107726480627728755907261429756827044605119692800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5087044399771692277170176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (69350324102833795913670335646670651109052464091510406357292394761610141124679877916825756179706950681551355290453578815290940154698015293743 : Int) * 5090310334198664705909025 * (39224639359441792499192337402965277889507951105616978013534301849233063702706169507882974431062422033775107726480627728755907261429756827044605119692800000000000 : Int) = (69350324102833795913670335646670651109052464091510406357292394761610141124679877916825756179706950681551355290453578815290940154698015293743 : Int) * 39249821978267633313793717495893337499772445728966681628209578257561493473379032654915211110890136097510055965653714724243639415568349944288360915775218505859375 * (5087044399771692277170176 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogP6) / ((1 : Rat) - (q11EdgeS001G034082F00LogY ^ 2))) = N3.frac (69350324102833795913670335646670651109052464091510406357292394761610141124679877916825756179706950681551355290453578815290940154698015293743) (39224639359441792499192337402965277889507951105616978013534301849233063702706169507882974431062422033775107726480627728755907261429756827044605119692800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39224639359441792499192337402965277889507951105616978013534301849233063702706169507882974431062422033775107726480627728755907261429756827044605119692800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19612319679720896249596168701482638944753975552808489006767150924616531851353084753941487215531211016887553863240313864377953630714878413522302559846400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (69350324102833795913670335646670651109052464091510406357292394761610141124679877916825756179706950681551355290453578815290940154698015293743 : Int) * (19612319679720896249596168701482638944753975552808489006767150924616531851353084753941487215531211016887553863240313864377953630714878413522302559846400000000000 : Int) = (69350324102833795913670335646670651109052464091510406357292394761610141124679877916825756179706950681551355290453578815290940154698015293743 : Int) * 1 * 39224639359441792499192337402965277889507951105616978013534301849233063702706169507882974431062422033775107726480627728755907261429756827044605119692800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogP6) / ((1 : Rat) - (q11EdgeS001G034082F00LogY ^ 2)))) = N3.frac (69350324102833795913670335646670651109052464091510406357292394761610141124679877916825756179706950681551355290453578815290940154698015293743) (19612319679720896249596168701482638944753975552808489006767150924616531851353084753941487215531211016887553863240313864377953630714878413522302559846400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G034082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G034082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G034082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G034082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((72291248895 : Int) * 1099511627776 - (1156659982319 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G034082F00LogUp - q11EdgeS001G034082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1156659982319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1156659982319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1156659982319 : Int) = (1 : Int) * 1099511627776 * (1156659982319 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G034082F00LogUp - q11EdgeS001G034082F00LogDown) / q11EdgeS001G034082F00LogDown) = N3.frac (1) (1156659982319) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (84817626709376516686381491434213246123752141026021025550818353400640990225511193041141326500572016072653518376956271299247287227001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19612319679720896249596168701482638944753975552808489006767150924616531851353084753941487215531211016887553863240313864377953630714878413522302559846400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (71911838825643286248519285238769676130764577026964459691479553390260616788294644097785453123614440395254364165214484169385829979287887516248442719436800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((4297744754328623871114387979846317671493809347839769893831706523793911641218096999275039344749481301335678296260102920336793707877222264 : Int) * 19612319679720896249596168701482638944753975552808489006767150924616531851353084753941487215531211016887553863240313864377953630714878413522302559846400000000000 - (69350324102833795913670335646670651109052464091510406357292394761610141124679877916825756179706950681551355290453578815290940154698015293743 : Int) * 84817626709376516686381491434213246123752141026021025550818353400640990225511193041141326500572016072653518376956271299247287227001953125) * (71911838825643286248519285238769676130764577026964459691479553390260616788294644097785453123614440395254364165214484169385829979287887516248442719436800000000000 : Int) = (3643803064025932250594745417269539360827725750785685424428123445094894674748994672564487648150479155684611862571834458130873267579782696950863223994935494589353 : Int) * 84817626709376516686381491434213246123752141026021025550818353400640990225511193041141326500572016072653518376956271299247287227001953125 * 19612319679720896249596168701482638944753975552808489006767150924616531851353084753941487215531211016887553863240313864377953630714878413522302559846400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogP6) / ((1 : Rat) - (q11EdgeS001G034082F00LogY ^ 2))))) = N3.frac (3643803064025932250594745417269539360827725750785685424428123445094894674748994672564487648150479155684611862571834458130873267579782696950863223994935494589353) (71911838825643286248519285238769676130764577026964459691479553390260616788294644097785453123614440395254364165214484169385829979287887516248442719436800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G034082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (71911838825643286248519285238769676130764577026964459691479553390260616788294644097785453123614440395254364165214484169385829979287887516248442719436800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (702264051031672717270696144909860118464497822528949801674605013576763835823189883767436065660297269484905900050922696966658495891483276525863698432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((3643803064025932250594745417269539360827725750785685424428123445094894674748994672564487648150479155684611862571834458130873267579782696950863223994935494589353 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 71911838825643286248519285238769676130764577026964459691479553390260616788294644097785453123614440395254364165214484169385829979287887516248442719436800000000000) * (702264051031672717270696144909860118464497822528949801674605013576763835823189883767436065660297269484905900050922696966658495891483276525863698432000000000000000000000 : Int) = (1495901055240756732654172872376596869070603127514637053896352771758533997024078326507696374027462954284981118199182441526914337432409629266683912157426371484371803593057 : Int) * 71911838825643286248519285238769676130764577026964459691479553390260616788294644097785453123614440395254364165214484169385829979287887516248442719436800000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogP6) / ((1 : Rat) - (q11EdgeS001G034082F00LogY ^ 2))))) + ((q11EdgeS001G034082F00LogK : Rat) * L2.lo)) = N3.frac (1495901055240756732654172872376596869070603127514637053896352771758533997024078326507696374027462954284981118199182441526914337432409629266683912157426371484371803593057) (702264051031672717270696144909860118464497822528949801674605013576763835823189883767436065660297269484905900050922696966658495891483276525863698432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (84817626709376516686381491434213246123752141026021025550818353400640990225511193041141326500572016072653518376956271299247287227001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19612319679720896249596168701482638944753975552808489006767150924616531851353084753941487215531211016887553863240313864377953630714878413522302559846400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (43147103295385971749111571143261805678458746216178675814887732034156370072976786458671271874168664237152618499128690501631497987572732509749065631662080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((4297744754328623871114387979846317671493809347839769893831706523793911641218096999275039344749481301335678296260102920336793707877222264 : Int) * 19612319679720896249596168701482638944753975552808489006767150924616531851353084753941487215531211016887553863240313864377953630714878413522302559846400000000000 + (69350324102833795913670335646670651109052464091510406357292394761610141124679877916825756179706950681551355290453578815290940154698015293743 : Int) * 84817626709376516686381491434213246123752141026021025550818353400640990225511193041141326500572016072653518376956271299247287227001953125) * (43147103295385971749111571143261805678458746216178675814887732034156370072976786458671271874168664237152618499128690501631497987572732509749065631662080000000000 : Int) = (2186281838415559350661988676414192318516784927316762119536704909059582592821483340489777209838878956244800444733811257877349923825865364957798071077632564046081 : Int) * 84817626709376516686381491434213246123752141026021025550818353400640990225511193041141326500572016072653518376956271299247287227001953125 * 19612319679720896249596168701482638944753975552808489006767150924616531851353084753941487215531211016887553863240313864377953630714878413522302559846400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogP6) / ((1 : Rat) - (q11EdgeS001G034082F00LogY ^ 2))))) = N3.frac (2186281838415559350661988676414192318516784927316762119536704909059582592821483340489777209838878956244800444733811257877349923825865364957798071077632564046081) (43147103295385971749111571143261805678458746216178675814887732034156370072976786458671271874168664237152618499128690501631497987572732509749065631662080000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (43147103295385971749111571143261805678458746216178675814887732034156370072976786458671271874168664237152618499128690501631497987572732509749065631662080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1156659982319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (43147103295385971749111571143261805678458746216178675814887732034156370072976786458671271874168664237152618499128690501631497987572732509749065631662080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2186281838415559350661988676414192318516784927316762119536704909059582592821483340489777209838878956244800444733811257877349923825865364957798071077632564046081 : Int) * 1156659982319 + (1 : Int) * 43147103295385971749111571143261805678458746216178675814887732034156370072976786458671271874168664237152618499128690501631497987572732509749065631662080000000000) * (43147103295385971749111571143261805678458746216178675814887732034156370072976786458671271874168664237152618499128690501631497987572732509749065631662080000000000 : Int) = (2186281838452862537384918159751757174252045090142133175103219104489895062724057260587633336711828181699803574008674179745470211595708107030803323357952564046081 : Int) * 43147103295385971749111571143261805678458746216178675814887732034156370072976786458671271874168664237152618499128690501631497987572732509749065631662080000000000 * 1156659982319 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogP6) / ((1 : Rat) - (q11EdgeS001G034082F00LogY ^ 2))))) + ((q11EdgeS001G034082F00LogUp - q11EdgeS001G034082F00LogDown) / q11EdgeS001G034082F00LogDown)) = N3.frac (2186281838452862537384918159751757174252045090142133175103219104489895062724057260587633336711828181699803574008674179745470211595708107030803323357952564046081) (43147103295385971749111571143261805678458746216178675814887732034156370072976786458671271874168664237152618499128690501631497987572732509749065631662080000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G034082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (43147103295385971749111571143261805678458746216178675814887732034156370072976786458671271874168664237152618499128690501631497987572732509749065631662080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2106792153095018151812088434729580355393493467586849405023815040730291507469569651302308196980891808454717700152768090899975487674449829577591095296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2186281838452862537384918159751757174252045090142133175103219104489895062724057260587633336711828181699803574008674179745470211595708107030803323357952564046081 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 43147103295385971749111571143261805678458746216178675814887732034156370072976786458671271874168664237152618499128690501631497987572732509749065631662080000000000) * (2106792153095018151812088434729580355393493467586849405023815040730291507469569651302308196980891808454717700152768090899975487674449829577591095296000000000000000000000 : Int) = (4487703165724091642647944018461635893979521509160146871527032986959268704222592579774622806557021238229213387414348081298438525312132430786632785443163365665113281721309 : Int) * 43147103295385971749111571143261805678458746216178675814887732034156370072976786458671271874168664237152618499128690501631497987572732509749065631662080000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogP6) / ((1 : Rat) - (q11EdgeS001G034082F00LogY ^ 2))))) + ((q11EdgeS001G034082F00LogUp - q11EdgeS001G034082F00LogDown) / q11EdgeS001G034082F00LogDown)) + ((q11EdgeS001G034082F00LogK : Rat) * L2.hi)) = N3.frac (4487703165724091642647944018461635893979521509160146871527032986959268704222592579774622806557021238229213387414348081298438525312132430786632785443163365665113281721309) (2106792153095018151812088434729580355393493467586849405023815040730291507469569651302308196980891808454717700152768090899975487674449829577591095296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (702264051031672717270696144909860118464497822528949801674605013576763835823189883767436065660297269484905900050922696966658495891483276525863698432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2342082870144 : Int) * 702264051031672717270696144909860118464497822528949801674605013576763835823189883767436065660297269484905900050922696966658495891483276525863698432000000000000000000000 ≤ (1495901055240756732654172872376596869070603127514637053896352771758533997024078326507696374027462954284981118199182441526914337432409629266683912157426371484371803593057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 388008784009402530292206780273082647453984359265391510355985215340532757056833133220454369962824583583118208510829334214055601956245589726233263442911113399067561951232 rfl
  have hInt114 : (1495901055240756732654172872376596869070603127514637053896352771758533997024078326507696374027462954284981118199182441526914337432409629266683912157426371484371803593057 : Int) * 1099511627776 < ((2342082870144 : Int)+1) * 702264051031672717270696144909860118464497822528949801674605013576763835823189883767436065660297269484905900050922696966658495891483276525863698432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314255267022270186978489364636777471010513463263558291318619798236231078766356750546981695697472685901787691540093362752602893935237686799630434989088886600932438048767 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogP6) / ((1 : Rat) - (q11EdgeS001G034082F00LogY ^ 2))))) + ((q11EdgeS001G034082F00LogK : Rat) * L2.lo))) = N3.frac (2342082870144) 1099511627776 := root129_rdn_cert (2342082870144 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2106792153095018151812088434729580355393493467586849405023815040730291507469569651302308196980891808454717700152768090899975487674449829577591095296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2342082870146 : Int)-1) * 2106792153095018151812088434729580355393493467586849405023815040730291507469569651302308196980891808454717700152768090899975487674449829577591095296000000000000000000000 < (4487703165724091642647944018461635893979521509160146871527032986959268704222592579774622806557021238229213387414348081298438525312132430786632785443163365665113281721309 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1059933809909216720459821505850341522160399803859673608011702933508656852757838205556877339860682952472175344721680330290179214999604618531621375219413280833725775478783 rfl
  have hInt118 : (4487703165724091642647944018461635893979521509160146871527032986959268704222592579774622806557021238229213387414348081298438525312132430786632785443163365665113281721309 : Int) * 1099511627776 ≤ (2342082870146 : Int) * 2106792153095018151812088434729580355393493467586849405023815040730291507469569651302308196980891808454717700152768090899975487674449829577591095296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1046858343185801431352266928879238833233093663727175797012112107221634654711731445745430857120208855982542355431087760609796272674845211045969720076586719166274224521216 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogP6) / ((1 : Rat) - (q11EdgeS001G034082F00LogY ^ 2))))) + ((q11EdgeS001G034082F00LogUp - q11EdgeS001G034082F00LogDown) / q11EdgeS001G034082F00LogDown)) + ((q11EdgeS001G034082F00LogK : Rat) * L2.hi))) = N3.frac (2342082870146) 1099511627776 := root129_rup_cert (2342082870146 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G034082F00LogPositive.lo = N3.frac (18297522423) (8589934592) := rfl
  have hBridge121 : q11EdgeS001G034082F00LogPositive.hi = N3.frac (1171041435073) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2342082870144 : Int) * 8589934592 = (18297522423 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogP6) / ((1 : Rat) - (q11EdgeS001G034082F00LogY ^ 2))))) + ((q11EdgeS001G034082F00LogK : Rat) * L2.lo))) = q11EdgeS001G034082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2342082870146 : Int) * 549755813888 = (1171041435073 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G034082F00LogY * q11EdgeS001G034082F00LogP6) / ((1 : Rat) - (q11EdgeS001G034082F00LogY ^ 2))))) + ((q11EdgeS001G034082F00LogUp - q11EdgeS001G034082F00LogDown) / q11EdgeS001G034082F00LogDown)) + ((q11EdgeS001G034082F00LogK : Rat) * L2.hi))) = q11EdgeS001G034082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G034082F00LogValue : QI := ⟨((18297522423 : Rat) / 8589934592), ((1171041435073 : Rat) / 549755813888)⟩
theorem q11EdgeS001G034082F00LogValue_exact : logI q11EdgeS001G034082F00LogArgument = q11EdgeS001G034082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G034082F00LogArgument q11EdgeS001G034082F00LogK q11EdgeS001G034082F00LogPositive q11EdgeS001G034082F00LogValue q11EdgeS001G034082F00LogK_exact q11EdgeS001G034082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082F00LogArgument = N3.frac (338839014363214360698126667365680939548041) (40262203449071947362832730078226025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40262203449071947362832730078226025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40262203449071947362832730078226024999999 rfl
  have hInt7 : (0 : Int) * 40262203449071947362832730078226025000000 < (338839014363214360698126667365680939548041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338839014363214360698126667365680939548040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G034082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G034082F00LogPositive.lo = N3.frac (18297522423) (8589934592) := rfl
  have hBridge10 : q11EdgeS001G034082F00LogPositive.hi = N3.frac (1171041435073) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G034082F00LogValue.lo = N3.frac (18297522423) (8589934592) := rfl
  have hBridge12 : q11EdgeS001G034082F00LogValue.hi = N3.frac (1171041435073) (549755813888) := rfl
  have hInt13 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (18297522423 : Int) * 8589934592 = (18297522423 : Int) * 8589934592 := rfl
  have hBridge16 : q11EdgeS001G034082F00LogPositive.lo = q11EdgeS001G034082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1171041435073 : Int) * 549755813888 = (1171041435073 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G034082F00LogPositive.hi = q11EdgeS001G034082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G034082F00AtanMagnitude : Rat := ((27690901065595869449 : Rat) / 1247571390000000000)
def q11EdgeS001G034082F00AtanReduced : Rat := ((1247571390000000000 : Rat) / 27690901065595869449)
def q11EdgeS001G034082F00AtanRatio : Rat := ((1247571390000000000 : Rat) / 27690901065595869449)
def q11EdgeS001G034082F00AtanDown : Rat := ((49536822457 : Rat) / 1099511627776)
def q11EdgeS001G034082F00AtanUp : Rat := ((24768411229 : Rat) / 549755813888)
def q11EdgeS001G034082F00AtanIndex : Nat := 0
theorem q11EdgeS001G034082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G034082F00AtanArgument = q11EdgeS001G034082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G034082F00AtanArgument = N3.frac (27690901065595869449) (1247571390000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1247571390000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1247571389999999999 rfl
  have hInt5 : (0 : Int) * 1247571390000000000 ≤ (27690901065595869449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27690901065595869449 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G034082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G034082F00AtanMagnitude = N3.frac (27690901065595869449) (1247571390000000000) := rfl
  have hInt8 : (1247571390000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1247571390000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (27690901065595869449 : Int) * 1247571390000000000 = (27690901065595869449 : Int) * 1247571390000000000 := rfl
  have hBridge11 : q11EdgeS001G034082F00AtanArgument = q11EdgeS001G034082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G034082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G034082F00AtanMagnitude = q11EdgeS001G034082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G034082F00AtanMagnitude = N3.frac (27690901065595869449) (1247571390000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1247571390000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1247571389999999999 rfl
  have hInt5 : (1 : Int) * 1247571390000000000 < (27690901065595869449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26443329675595869448 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G034082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1247571390000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27690901065595869449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (27690901065595869449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1247571390000000000 * (27690901065595869449 : Int) = (1247571390000000000 : Int) * 1 * (27690901065595869449 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G034082F00AtanMagnitude) = N3.frac (1247571390000000000) (27690901065595869449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G034082F00AtanReduced = N3.frac (1247571390000000000) (27690901065595869449) := rfl
  have hInt14 : (27690901065595869449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (27690901065595869449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1247571390000000000 : Int) * 27690901065595869449 = (1247571390000000000 : Int) * 27690901065595869449 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G034082F00AtanMagnitude) = q11EdgeS001G034082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G034082F00AtanIndex_exact : atIdx q11EdgeS001G034082F00AtanReduced = q11EdgeS001G034082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G034082F00AtanReduced = N3.frac (1247571390000000000) (27690901065595869449) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (27690901065595869449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27690901065595869448 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1247571390000000000 : Int) * 8 < (1 : Int) * 27690901065595869449 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17710329945595869448 rfl
  have hBridge13 : q11EdgeS001G034082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G034082F00AtanIndex]
theorem q11EdgeS001G034082F00AtanRatio_exact : (q11EdgeS001G034082F00AtanReduced - (q11EdgeS001G034082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G034082F00AtanReduced * ((q11EdgeS001G034082F00AtanIndex : Rat) / 4)) = q11EdgeS001G034082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G034082F00AtanReduced = N3.frac (1247571390000000000) (27690901065595869449) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G034082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G034082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G034082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G034082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (27690901065595869449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27690901065595869449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1247571390000000000 : Int) * 1 - (0 : Int) * 27690901065595869449) * (27690901065595869449 : Int) = (1247571390000000000 : Int) * 27690901065595869449 * 1 := rfl
  have hBridge16 : (q11EdgeS001G034082F00AtanReduced - ((q11EdgeS001G034082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1247571390000000000) (27690901065595869449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (27690901065595869449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1247571390000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 27690901065595869449 * 1 := rfl
  have hBridge22 : (q11EdgeS001G034082F00AtanReduced * ((q11EdgeS001G034082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G034082F00AtanReduced * ((q11EdgeS001G034082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (27690901065595869449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27690901065595869449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1247571390000000000 : Int) * 1 * (27690901065595869449 : Int) = (1247571390000000000 : Int) * 27690901065595869449 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G034082F00AtanReduced - ((q11EdgeS001G034082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G034082F00AtanReduced * ((q11EdgeS001G034082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1247571390000000000) (27690901065595869449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G034082F00AtanRatio = N3.frac (1247571390000000000) (27690901065595869449) := rfl
  have hInt35 : (27690901065595869449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (27690901065595869449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1247571390000000000 : Int) * 27690901065595869449 = (1247571390000000000 : Int) * 27690901065595869449 := rfl
  have hBridge38 : ((q11EdgeS001G034082F00AtanReduced - ((q11EdgeS001G034082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G034082F00AtanReduced * ((q11EdgeS001G034082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G034082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G034082F00AtanDown_exact : rdn q11EdgeS001G034082F00AtanRatio = q11EdgeS001G034082F00AtanDown := by
  have hBridge1 : q11EdgeS001G034082F00AtanRatio = N3.frac (1247571390000000000) (27690901065595869449) := rfl
  have hInt2 : 0 < (27690901065595869449 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (49536822457 : Int) * 27690901065595869449 ≤ (1247571390000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24892232832336583807 rfl
  have hInt4 : (1247571390000000000 : Int) * 1099511627776 < ((49536822457 : Int)+1) * 27690901065595869449 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2798668233259285641 rfl
  have hBridge5 : (rdn q11EdgeS001G034082F00AtanRatio) = N3.frac (49536822457) 1099511627776 := root129_rdn_cert (49536822457 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G034082F00AtanDown = N3.frac (49536822457) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49536822457 : Int) * 1099511627776 = (49536822457 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G034082F00AtanRatio) = q11EdgeS001G034082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G034082F00AtanUp_exact : rup q11EdgeS001G034082F00AtanRatio = q11EdgeS001G034082F00AtanUp := by
  have hBridge1 : q11EdgeS001G034082F00AtanRatio = N3.frac (1247571390000000000) (27690901065595869449) := rfl
  have hInt2 : 0 < (27690901065595869449 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((49536822458 : Int)-1) * 27690901065595869449 < (1247571390000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24892232832336583806 rfl
  have hInt4 : (1247571390000000000 : Int) * 1099511627776 ≤ (49536822458 : Int) * 27690901065595869449 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2798668233259285642 rfl
  have hBridge5 : (rup q11EdgeS001G034082F00AtanRatio) = N3.frac (49536822458) 1099511627776 := root129_rup_cert (49536822458 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G034082F00AtanUp = N3.frac (24768411229) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49536822458 : Int) * 549755813888 = (24768411229 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G034082F00AtanRatio) = q11EdgeS001G034082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G034082F00AtanH0 : Rat := ((8941449266984861525994747999231586436657314994351056327198941202682325994276211350015736787168838398410031359615300872575733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G034082F00AtanH1 : Rat := ((2464064763312845019915653480793289682545410597176388766909952540797936392760340620366079059599192443 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G034082F00AtanH2 : Rat := ((1222652558703826959735667208830607612411112226895322837826216266336396136213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G034082F00AtanH3 : Rat := ((144460614860679289671856793714460611572070900073439 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G034082F00AtanH4 : Rat := ((13276098944748693866116295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G034082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G034082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G034082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G034082F00AtanP1 : Rat := ((2453896779136339516849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G034082F00AtanP2 : Rat := ((6021609402655701043510943122596618754888801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G034082F00AtanP3 : Rat := ((14776407918393922153269915957559711990891761652434570085060908049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G034082F00AtanP4 : Rat := ((36259779798151548741443356252291416021757497578450683712328113430238507207137875217601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G034082F00AtanP5 : Rat := ((88977756858876996469220468617136878359478112236416907463718973828921442727402303944831200278475171080859249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G034082F00AtanP6 : Rat := ((218342230970774603573461566155796567599359952895175265288464725266513812241354713771630330994741857943622518753065938120432986401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G034082F00AtanH6_exact : hsum (-q11EdgeS001G034082F00AtanDown ^ 2) 6 0 = q11EdgeS001G034082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G034082F00AtanDown = N3.frac (49536822457) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49536822457 : Int) * (49536822457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2453896779136339516849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanDown) = N3.frac (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F00AtanDown ^ 2) = (q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanDown) := pow_two q11EdgeS001G034082F00AtanDown
  have hBridge8 : (q11EdgeS001G034082F00AtanDown ^ 2) = N3.frac (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082F00AtanDown ^ 2)) = N3.frac (-2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G034082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G034082F00AtanH5_exact : hsum (-q11EdgeS001G034082F00AtanDown ^ 2) 5 1 = q11EdgeS001G034082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G034082F00AtanDown = N3.frac (49536822457) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49536822457 : Int) * (49536822457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2453896779136339516849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanDown) = N3.frac (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F00AtanDown ^ 2) = (q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanDown) := pow_two q11EdgeS001G034082F00AtanDown
  have hBridge8 : (q11EdgeS001G034082F00AtanDown ^ 2) = N3.frac (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082F00AtanDown ^ 2)) = N3.frac (-2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2453896779136339516849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G034082F00AtanDown ^ 2)) * q11EdgeS001G034082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G034082F00AtanDown ^ 2)) * q11EdgeS001G034082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G034082F00AtanDown ^ 2)) * q11EdgeS001G034082F00AtanH6)) = q11EdgeS001G034082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082F00AtanDown ^ 2) 5 0 q11EdgeS001G034082F00AtanH6 q11EdgeS001G034082F00AtanH5 q11EdgeS001G034082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a09e3b24dcdb3498 : q11EdgeS001G034082F00AtanH4 = N3.frac (13276098944748693866116295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G034082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F00AtanH4_exact : hsum (-q11EdgeS001G034082F00AtanDown ^ 2) 4 2 = q11EdgeS001G034082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G034082F00AtanDown = N3.frac (49536822457) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49536822457 : Int) * (49536822457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2453896779136339516849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanDown) = N3.frac (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F00AtanDown ^ 2) = (q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanDown) := pow_two q11EdgeS001G034082F00AtanDown
  have hBridge8 : (q11EdgeS001G034082F00AtanDown ^ 2) = N3.frac (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082F00AtanDown ^ 2)) = N3.frac (-2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082F00AtanH4 = N3.frac (13276098944748693866116295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a09e3b24dcdb3498
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2453896779136339516849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2453896779136339516849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G034082F00AtanDown ^ 2)) * q11EdgeS001G034082F00AtanH5) = N3.frac (-2453896779136339516849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2453896779136339516849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13276098944748693866116295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G034082F00AtanDown ^ 2)) * q11EdgeS001G034082F00AtanH5)) = N3.frac (13276098944748693866116295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13276098944748693866116295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13276098944748693866116295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G034082F00AtanDown ^ 2)) * q11EdgeS001G034082F00AtanH5)) = q11EdgeS001G034082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082F00AtanDown ^ 2) 4 1 q11EdgeS001G034082F00AtanH5 q11EdgeS001G034082F00AtanH4 q11EdgeS001G034082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4c1decf2dabdb923 : q11EdgeS001G034082F00AtanH3 = N3.frac (144460614860679289671856793714460611572070900073439) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G034082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F00AtanH3_exact : hsum (-q11EdgeS001G034082F00AtanDown ^ 2) 3 3 = q11EdgeS001G034082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G034082F00AtanDown = N3.frac (49536822457) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49536822457 : Int) * (49536822457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2453896779136339516849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanDown) = N3.frac (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F00AtanDown ^ 2) = (q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanDown) := pow_two q11EdgeS001G034082F00AtanDown
  have hBridge8 : (q11EdgeS001G034082F00AtanDown ^ 2) = N3.frac (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082F00AtanDown ^ 2)) = N3.frac (-2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082F00AtanH3 = N3.frac (144460614860679289671856793714460611572070900073439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4c1decf2dabdb923
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082F00AtanH4 = N3.frac (13276098944748693866116295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a09e3b24dcdb3498
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2453896779136339516849 : Int) * (13276098944748693866116295 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-32578176440014175758286389207343910552345954455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082F00AtanDown ^ 2)) * q11EdgeS001G034082F00AtanH4) = N3.frac (-32578176440014175758286389207343910552345954455) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-32578176440014175758286389207343910552345954455 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144460614860679289671856793714460611572070900073439 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G034082F00AtanDown ^ 2)) * q11EdgeS001G034082F00AtanH4)) = N3.frac (144460614860679289671856793714460611572070900073439) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144460614860679289671856793714460611572070900073439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144460614860679289671856793714460611572070900073439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G034082F00AtanDown ^ 2)) * q11EdgeS001G034082F00AtanH4)) = q11EdgeS001G034082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082F00AtanDown ^ 2) 3 2 q11EdgeS001G034082F00AtanH4 q11EdgeS001G034082F00AtanH3 q11EdgeS001G034082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_851dac356fe60009 : q11EdgeS001G034082F00AtanH2 = N3.frac (1222652558703826959735667208830607612411112226895322837826216266336396136213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G034082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F00AtanH2_exact : hsum (-q11EdgeS001G034082F00AtanDown ^ 2) 2 4 = q11EdgeS001G034082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G034082F00AtanDown = N3.frac (49536822457) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49536822457 : Int) * (49536822457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2453896779136339516849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanDown) = N3.frac (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F00AtanDown ^ 2) = (q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanDown) := pow_two q11EdgeS001G034082F00AtanDown
  have hBridge8 : (q11EdgeS001G034082F00AtanDown ^ 2) = N3.frac (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082F00AtanDown ^ 2)) = N3.frac (-2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082F00AtanH2 = N3.frac (1222652558703826959735667208830607612411112226895322837826216266336396136213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_851dac356fe60009
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082F00AtanH3 = N3.frac (144460614860679289671856793714460611572070900073439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4c1decf2dabdb923
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2453896779136339516849 : Int) * (144460614860679289671856793714460611572070900073439 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-354491437518676133111591836846983811466822727896220030411366231877873711 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082F00AtanDown ^ 2)) * q11EdgeS001G034082F00AtanH3) = N3.frac (-354491437518676133111591836846983811466822727896220030411366231877873711) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-354491437518676133111591836846983811466822727896220030411366231877873711 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222652558703826959735667208830607612411112226895322837826216266336396136213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G034082F00AtanDown ^ 2)) * q11EdgeS001G034082F00AtanH3)) = N3.frac (1222652558703826959735667208830607612411112226895322837826216266336396136213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222652558703826959735667208830607612411112226895322837826216266336396136213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222652558703826959735667208830607612411112226895322837826216266336396136213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G034082F00AtanDown ^ 2)) * q11EdgeS001G034082F00AtanH3)) = q11EdgeS001G034082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082F00AtanDown ^ 2) 2 3 q11EdgeS001G034082F00AtanH3 q11EdgeS001G034082F00AtanH2 q11EdgeS001G034082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_899f183ec6dbcf4c : q11EdgeS001G034082F00AtanH1 = N3.frac (2464064763312845019915653480793289682545410597176388766909952540797936392760340620366079059599192443) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G034082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F00AtanH1_exact : hsum (-q11EdgeS001G034082F00AtanDown ^ 2) 1 5 = q11EdgeS001G034082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G034082F00AtanDown = N3.frac (49536822457) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49536822457 : Int) * (49536822457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2453896779136339516849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanDown) = N3.frac (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F00AtanDown ^ 2) = (q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanDown) := pow_two q11EdgeS001G034082F00AtanDown
  have hBridge8 : (q11EdgeS001G034082F00AtanDown ^ 2) = N3.frac (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082F00AtanDown ^ 2)) = N3.frac (-2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082F00AtanH1 = N3.frac (2464064763312845019915653480793289682545410597176388766909952540797936392760340620366079059599192443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_899f183ec6dbcf4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082F00AtanH2 = N3.frac (1222652558703826959735667208830607612411112226895322837826216266336396136213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_851dac356fe60009
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2453896779136339516849 : Int) * (1222652558703826959735667208830607612411112226895322837826216266336396136213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3000263175806125250596589832543009820713126145545182378880516236727390516299214910442150812552837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082F00AtanDown ^ 2)) * q11EdgeS001G034082F00AtanH2) = N3.frac (-3000263175806125250596589832543009820713126145545182378880516236727390516299214910442150812552837) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3000263175806125250596589832543009820713126145545182378880516236727390516299214910442150812552837 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464064763312845019915653480793289682545410597176388766909952540797936392760340620366079059599192443 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G034082F00AtanDown ^ 2)) * q11EdgeS001G034082F00AtanH2)) = N3.frac (2464064763312845019915653480793289682545410597176388766909952540797936392760340620366079059599192443) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464064763312845019915653480793289682545410597176388766909952540797936392760340620366079059599192443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464064763312845019915653480793289682545410597176388766909952540797936392760340620366079059599192443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G034082F00AtanDown ^ 2)) * q11EdgeS001G034082F00AtanH2)) = q11EdgeS001G034082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082F00AtanDown ^ 2) 1 4 q11EdgeS001G034082F00AtanH2 q11EdgeS001G034082F00AtanH1 q11EdgeS001G034082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_92ebcbc5428811d5 : q11EdgeS001G034082F00AtanH0 = N3.frac (8941449266984861525994747999231586436657314994351056327198941202682325994276211350015736787168838398410031359615300872575733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G034082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F00AtanH0_exact : hsum (-q11EdgeS001G034082F00AtanDown ^ 2) 0 6 = q11EdgeS001G034082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G034082F00AtanDown = N3.frac (49536822457) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49536822457 : Int) * (49536822457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2453896779136339516849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanDown) = N3.frac (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F00AtanDown ^ 2) = (q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanDown) := pow_two q11EdgeS001G034082F00AtanDown
  have hBridge8 : (q11EdgeS001G034082F00AtanDown ^ 2) = N3.frac (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082F00AtanDown ^ 2)) = N3.frac (-2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082F00AtanH0 = N3.frac (8941449266984861525994747999231586436657314994351056327198941202682325994276211350015736787168838398410031359615300872575733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_92ebcbc5428811d5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082F00AtanH1 = N3.frac (2464064763312845019915653480793289682545410597176388766909952540797936392760340620366079059599192443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_899f183ec6dbcf4c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2453896779136339516849 : Int) * (2464064763312845019915653480793289682545410597176388766909952540797936392760340620366079059599192443 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-6046560586276737163011931758849707895115577802203144759293467731018016012143389375984361946839187515373131270269191972107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082F00AtanDown ^ 2)) * q11EdgeS001G034082F00AtanH1) = N3.frac (-6046560586276737163011931758849707895115577802203144759293467731018016012143389375984361946839187515373131270269191972107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-6046560586276737163011931758849707895115577802203144759293467731018016012143389375984361946839187515373131270269191972107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8941449266984861525994747999231586436657314994351056327198941202682325994276211350015736787168838398410031359615300872575733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G034082F00AtanDown ^ 2)) * q11EdgeS001G034082F00AtanH1)) = N3.frac (8941449266984861525994747999231586436657314994351056327198941202682325994276211350015736787168838398410031359615300872575733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8941449266984861525994747999231586436657314994351056327198941202682325994276211350015736787168838398410031359615300872575733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8941449266984861525994747999231586436657314994351056327198941202682325994276211350015736787168838398410031359615300872575733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G034082F00AtanDown ^ 2)) * q11EdgeS001G034082F00AtanH1)) = q11EdgeS001G034082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082F00AtanDown ^ 2) 0 5 q11EdgeS001G034082F00AtanH1 q11EdgeS001G034082F00AtanH0 q11EdgeS001G034082F00AtanH1_exact hBridge33
theorem q11EdgeS001G034082F00AtanP0_exact : (q11EdgeS001G034082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G034082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G034082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G034082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5f13d1d655a276c8 : q11EdgeS001G034082F00AtanP1 = N3.frac (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G034082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F00AtanP1_exact : (q11EdgeS001G034082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G034082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G034082F00AtanP1 = N3.frac (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5f13d1d655a276c8
  have hBridge2 : q11EdgeS001G034082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G034082F00AtanDown = N3.frac (49536822457) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49536822457 : Int) * (49536822457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2453896779136339516849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanDown) = N3.frac (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F00AtanDown ^ 2) = (q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanDown) := pow_two q11EdgeS001G034082F00AtanDown
  have hBridge10 : (q11EdgeS001G034082F00AtanDown ^ 2) = N3.frac (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2453896779136339516849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2453896779136339516849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F00AtanP0 * (q11EdgeS001G034082F00AtanDown ^ 2)) = N3.frac (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2453896779136339516849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2453896779136339516849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082F00AtanP0 * (q11EdgeS001G034082F00AtanDown ^ 2)) = q11EdgeS001G034082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F00AtanDown ^ 2) 0 q11EdgeS001G034082F00AtanP0 q11EdgeS001G034082F00AtanP1 q11EdgeS001G034082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2c18ffdacd55fc4d : q11EdgeS001G034082F00AtanP2 = N3.frac (6021609402655701043510943122596618754888801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G034082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F00AtanP2_exact : (q11EdgeS001G034082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G034082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G034082F00AtanP2 = N3.frac (6021609402655701043510943122596618754888801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2c18ffdacd55fc4d
  have hBridge2 : q11EdgeS001G034082F00AtanP1 = N3.frac (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5f13d1d655a276c8
  have hBridge3 : q11EdgeS001G034082F00AtanDown = N3.frac (49536822457) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49536822457 : Int) * (49536822457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2453896779136339516849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanDown) = N3.frac (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F00AtanDown ^ 2) = (q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanDown) := pow_two q11EdgeS001G034082F00AtanDown
  have hBridge10 : (q11EdgeS001G034082F00AtanDown ^ 2) = N3.frac (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2453896779136339516849 : Int) * (2453896779136339516849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (6021609402655701043510943122596618754888801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F00AtanP1 * (q11EdgeS001G034082F00AtanDown ^ 2)) = N3.frac (6021609402655701043510943122596618754888801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6021609402655701043510943122596618754888801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (6021609402655701043510943122596618754888801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082F00AtanP1 * (q11EdgeS001G034082F00AtanDown ^ 2)) = q11EdgeS001G034082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F00AtanDown ^ 2) 1 q11EdgeS001G034082F00AtanP1 q11EdgeS001G034082F00AtanP2 q11EdgeS001G034082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_461af0b78a6e2c7f : q11EdgeS001G034082F00AtanP3 = N3.frac (14776407918393922153269915957559711990891761652434570085060908049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G034082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F00AtanP3_exact : (q11EdgeS001G034082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G034082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G034082F00AtanP3 = N3.frac (14776407918393922153269915957559711990891761652434570085060908049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_461af0b78a6e2c7f
  have hBridge2 : q11EdgeS001G034082F00AtanP2 = N3.frac (6021609402655701043510943122596618754888801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2c18ffdacd55fc4d
  have hBridge3 : q11EdgeS001G034082F00AtanDown = N3.frac (49536822457) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49536822457 : Int) * (49536822457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2453896779136339516849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanDown) = N3.frac (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F00AtanDown ^ 2) = (q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanDown) := pow_two q11EdgeS001G034082F00AtanDown
  have hBridge10 : (q11EdgeS001G034082F00AtanDown ^ 2) = N3.frac (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6021609402655701043510943122596618754888801 : Int) * (2453896779136339516849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (14776407918393922153269915957559711990891761652434570085060908049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F00AtanP2 * (q11EdgeS001G034082F00AtanDown ^ 2)) = N3.frac (14776407918393922153269915957559711990891761652434570085060908049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14776407918393922153269915957559711990891761652434570085060908049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (14776407918393922153269915957559711990891761652434570085060908049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082F00AtanP2 * (q11EdgeS001G034082F00AtanDown ^ 2)) = q11EdgeS001G034082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F00AtanDown ^ 2) 2 q11EdgeS001G034082F00AtanP2 q11EdgeS001G034082F00AtanP3 q11EdgeS001G034082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9faf211e243bc312 : q11EdgeS001G034082F00AtanP4 = N3.frac (36259779798151548741443356252291416021757497578450683712328113430238507207137875217601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G034082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F00AtanP4_exact : (q11EdgeS001G034082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G034082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G034082F00AtanP4 = N3.frac (36259779798151548741443356252291416021757497578450683712328113430238507207137875217601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9faf211e243bc312
  have hBridge2 : q11EdgeS001G034082F00AtanP3 = N3.frac (14776407918393922153269915957559711990891761652434570085060908049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_461af0b78a6e2c7f
  have hBridge3 : q11EdgeS001G034082F00AtanDown = N3.frac (49536822457) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49536822457 : Int) * (49536822457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2453896779136339516849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanDown) = N3.frac (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F00AtanDown ^ 2) = (q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanDown) := pow_two q11EdgeS001G034082F00AtanDown
  have hBridge10 : (q11EdgeS001G034082F00AtanDown ^ 2) = N3.frac (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14776407918393922153269915957559711990891761652434570085060908049 : Int) * (2453896779136339516849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (36259779798151548741443356252291416021757497578450683712328113430238507207137875217601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F00AtanP3 * (q11EdgeS001G034082F00AtanDown ^ 2)) = N3.frac (36259779798151548741443356252291416021757497578450683712328113430238507207137875217601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36259779798151548741443356252291416021757497578450683712328113430238507207137875217601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (36259779798151548741443356252291416021757497578450683712328113430238507207137875217601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082F00AtanP3 * (q11EdgeS001G034082F00AtanDown ^ 2)) = q11EdgeS001G034082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F00AtanDown ^ 2) 3 q11EdgeS001G034082F00AtanP3 q11EdgeS001G034082F00AtanP4 q11EdgeS001G034082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_93fdddbae2e0a3ff : q11EdgeS001G034082F00AtanP5 = N3.frac (88977756858876996469220468617136878359478112236416907463718973828921442727402303944831200278475171080859249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G034082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F00AtanP5_exact : (q11EdgeS001G034082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G034082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G034082F00AtanP5 = N3.frac (88977756858876996469220468617136878359478112236416907463718973828921442727402303944831200278475171080859249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_93fdddbae2e0a3ff
  have hBridge2 : q11EdgeS001G034082F00AtanP4 = N3.frac (36259779798151548741443356252291416021757497578450683712328113430238507207137875217601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9faf211e243bc312
  have hBridge3 : q11EdgeS001G034082F00AtanDown = N3.frac (49536822457) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49536822457 : Int) * (49536822457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2453896779136339516849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanDown) = N3.frac (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F00AtanDown ^ 2) = (q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanDown) := pow_two q11EdgeS001G034082F00AtanDown
  have hBridge10 : (q11EdgeS001G034082F00AtanDown ^ 2) = N3.frac (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36259779798151548741443356252291416021757497578450683712328113430238507207137875217601 : Int) * (2453896779136339516849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (88977756858876996469220468617136878359478112236416907463718973828921442727402303944831200278475171080859249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F00AtanP4 * (q11EdgeS001G034082F00AtanDown ^ 2)) = N3.frac (88977756858876996469220468617136878359478112236416907463718973828921442727402303944831200278475171080859249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88977756858876996469220468617136878359478112236416907463718973828921442727402303944831200278475171080859249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (88977756858876996469220468617136878359478112236416907463718973828921442727402303944831200278475171080859249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082F00AtanP4 * (q11EdgeS001G034082F00AtanDown ^ 2)) = q11EdgeS001G034082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F00AtanDown ^ 2) 4 q11EdgeS001G034082F00AtanP4 q11EdgeS001G034082F00AtanP5 q11EdgeS001G034082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bd1e3d57ff3a2cb6 : q11EdgeS001G034082F00AtanP6 = N3.frac (218342230970774603573461566155796567599359952895175265288464725266513812241354713771630330994741857943622518753065938120432986401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G034082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F00AtanP6_exact : (q11EdgeS001G034082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G034082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G034082F00AtanP6 = N3.frac (218342230970774603573461566155796567599359952895175265288464725266513812241354713771630330994741857943622518753065938120432986401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bd1e3d57ff3a2cb6
  have hBridge2 : q11EdgeS001G034082F00AtanP5 = N3.frac (88977756858876996469220468617136878359478112236416907463718973828921442727402303944831200278475171080859249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_93fdddbae2e0a3ff
  have hBridge3 : q11EdgeS001G034082F00AtanDown = N3.frac (49536822457) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49536822457 : Int) * (49536822457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2453896779136339516849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanDown) = N3.frac (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F00AtanDown ^ 2) = (q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanDown) := pow_two q11EdgeS001G034082F00AtanDown
  have hBridge10 : (q11EdgeS001G034082F00AtanDown ^ 2) = N3.frac (2453896779136339516849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (88977756858876996469220468617136878359478112236416907463718973828921442727402303944831200278475171080859249 : Int) * (2453896779136339516849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (218342230970774603573461566155796567599359952895175265288464725266513812241354713771630330994741857943622518753065938120432986401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F00AtanP5 * (q11EdgeS001G034082F00AtanDown ^ 2)) = N3.frac (218342230970774603573461566155796567599359952895175265288464725266513812241354713771630330994741857943622518753065938120432986401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (218342230970774603573461566155796567599359952895175265288464725266513812241354713771630330994741857943622518753065938120432986401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (218342230970774603573461566155796567599359952895175265288464725266513812241354713771630330994741857943622518753065938120432986401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082F00AtanP5 * (q11EdgeS001G034082F00AtanDown ^ 2)) = q11EdgeS001G034082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F00AtanDown ^ 2) 5 q11EdgeS001G034082F00AtanP5 q11EdgeS001G034082F00AtanP6 q11EdgeS001G034082F00AtanP5_exact hBridge19
def q11EdgeS001G034082F00AtanSeries : QI := ⟨((6961119150553824674537877563088087523055690317970710807577538732516826705942485767876648213440504173745703419065838644755643036386633507654637772189634435597023 : Rat) / (45045 * 2 ^ 520)), ((6961119150694443912941605123269991240644768376053038585029766723298246553242195898299401255462699668766758945870847358139845518116577141245348632997798858865953 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G034082F00AtanShifted : QI := ⟨((6961119150553824674537877563088087523055690317970710807577538732516826705942485767876648213440504173745703419065838644755643036386633507654637772189634435597023 : Rat) / (45045 * 2 ^ 520)), ((6961119150694443912941605123269991240644768376053038585029766723298246553242195898299401255462699668766758945870847358139845518116577141245348632997798858865953 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G034082F00AtanPositive : QI := ⟨((4499501784742879798421702392502897058164360066355930321476128114441536245296889902163654606756036207694209622366035474874556724170350327977955700207990314060898502958880374307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4499501784745561897557612228064332032913304870772946945376197966765427080633863934503137582215374663603761381596439313307947975974635697311536027445725728829504183286504374749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G034082F00AtanValue : QI := ⟨((1677605479835 : Rat) / 1099511627776), ((1677605479837 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_11c766f931904277 : q11EdgeS001G034082F00AtanSeries.lo = N3.frac (6961119150553824674537877563088087523055690317970710807577538732516826705942485767876648213440504173745703419065838644755643036386633507654637772189634435597023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af5a82086b0e23b4 : q11EdgeS001G034082F00AtanSeries.hi = N3.frac (6961119150694443912941605123269991240644768376053038585029766723298246553242195898299401255462699668766758945870847358139845518116577141245348632997798858865953) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F00AtanSeries_exact : atser q11EdgeS001G034082F00AtanRatio = q11EdgeS001G034082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G034082F00AtanRatio q11EdgeS001G034082F00AtanDown q11EdgeS001G034082F00AtanUp q11EdgeS001G034082F00AtanH0 q11EdgeS001G034082F00AtanP6 q11EdgeS001G034082F00AtanSeries
    q11EdgeS001G034082F00AtanDown_exact q11EdgeS001G034082F00AtanUp_exact q11EdgeS001G034082F00AtanH0_exact q11EdgeS001G034082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082F00AtanDown = N3.frac (49536822457) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G034082F00AtanUp = N3.frac (24768411229) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G034082F00AtanH0 = N3.frac (8941449266984861525994747999231586436657314994351056327198941202682325994276211350015736787168838398410031359615300872575733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_92ebcbc5428811d5
  have hBridge7 : q11EdgeS001G034082F00AtanP6 = N3.frac (218342230970774603573461566155796567599359952895175265288464725266513812241354713771630330994741857943622518753065938120432986401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bd1e3d57ff3a2cb6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (49536822457 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49536822457 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G034082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (49536822457 : Int) * (8941449266984861525994747999231586436657314994351056327198941202682325994276211350015736787168838398410031359615300872575733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (442930984846901877119931921952391069739142689425492235210860450475656434950256679864337837382026343424961954549065479145421265907635981 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanH0) = N3.frac (442930984846901877119931921952391069739142689425492235210860450475656434950256679864337837382026343424961954549065479145421265907635981) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (49536822457 : Int) * (218342230970774603573461566155796567599359952895175265288464725266513812241354713771630330994741857943622518753065938120432986401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (10815980330464548292983123359572854570579492693404180248492551985634576724338221689265304549922671617499543826897780401086037131312632407257 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanP6) = N3.frac (10815980330464548292983123359572854570579492693404180248492551985634576724338221689265304549922671617499543826897780401086037131312632407257) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (10815980330464548292983123359572854570579492693404180248492551985634576724338221689265304549922671617499543826897780401086037131312632407257 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (10815980330464548292983123359572854570579492693404180248492551985634576724338221689265304549922671617499543826897780401086037131312632407257 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanP6) / (13 : Rat)) = N3.frac (10815980330464548292983123359572854570579492693404180248492551985634576724338221689265304549922671617499543826897780401086037131312632407257) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((442930984846901877119931921952391069739142689425492235210860450475656434950256679864337837382026343424961954549065479145421265907635981 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (10815980330464548292983123359572854570579492693404180248492551985634576724338221689265304549922671617499543826897780401086037131312632407257 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6961119150553824674537877563088087523055690317970710807577538732516826705942485767876648213440504173745703419065838644755643036386633507654637772189634435597023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanH0) - ((q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanP6) / (13 : Rat))) = N3.frac (6961119150553824674537877563088087523055690317970710807577538732516826705942485767876648213440504173745703419065838644755643036386633507654637772189634435597023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((442930984846901877119931921952391069739142689425492235210860450475656434950256679864337837382026343424961954549065479145421265907635981 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (10815980330464548292983123359572854570579492693404180248492551985634576724338221689265304549922671617499543826897780401086037131312632407257 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6961119150553824749492621253207407193428735199810592981693423097807795827995871028324264913104380480354263950029952954027481756788251687180875092186177017888033 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanH0) + ((q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanP6) / (13 : Rat))) = N3.frac (6961119150553824749492621253207407193428735199810592981693423097807795827995871028324264913104380480354263950029952954027481756788251687180875092186177017888033) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((24768411229 : Int) * 1099511627776 - (49536822457 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G034082F00AtanUp - q11EdgeS001G034082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6961119150553824749492621253207407193428735199810592981693423097807795827995871028324264913104380480354263950029952954027481756788251687180875092186177017888033 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6961119150694443912941605123269991240644768376053038585029766723298246553242195898299401255462699668766758945870847358139845518116577141245348632997798858865953 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanH0) + ((q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G034082F00AtanUp - q11EdgeS001G034082F00AtanDown)) = N3.frac (6961119150694443912941605123269991240644768376053038585029766723298246553242195898299401255462699668766758945870847358139845518116577141245348632997798858865953) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G034082F00AtanSeries.lo = N3.frac (6961119150553824674537877563088087523055690317970710807577538732516826705942485767876648213440504173745703419065838644755643036386633507654637772189634435597023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11c766f931904277
  have hBridge52 : q11EdgeS001G034082F00AtanSeries.hi = N3.frac (6961119150694443912941605123269991240644768376053038585029766723298246553242195898299401255462699668766758945870847358139845518116577141245348632997798858865953) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af5a82086b0e23b4
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6961119150553824674537877563088087523055690317970710807577538732516826705942485767876648213440504173745703419065838644755643036386633507654637772189634435597023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6961119150553824674537877563088087523055690317970710807577538732516826705942485767876648213440504173745703419065838644755643036386633507654637772189634435597023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanH0) - ((q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanP6) / (13 : Rat))) = q11EdgeS001G034082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6961119150694443912941605123269991240644768376053038585029766723298246553242195898299401255462699668766758945870847358139845518116577141245348632997798858865953 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6961119150694443912941605123269991240644768376053038585029766723298246553242195898299401255462699668766758945870847358139845518116577141245348632997798858865953 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanH0) + ((q11EdgeS001G034082F00AtanDown * q11EdgeS001G034082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G034082F00AtanUp - q11EdgeS001G034082F00AtanDown)) = q11EdgeS001G034082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e4e4fa8370e96820 : q11EdgeS001G034082F00AtanShifted.lo = N3.frac (6961119150553824674537877563088087523055690317970710807577538732516826705942485767876648213440504173745703419065838644755643036386633507654637772189634435597023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0ddd0fce7de45f91 : q11EdgeS001G034082F00AtanShifted.hi = N3.frac (6961119150694443912941605123269991240644768376053038585029766723298246553242195898299401255462699668766758945870847358139845518116577141245348632997798858865953) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F00AtanShifted_exact : atanS q11EdgeS001G034082F00AtanReduced = q11EdgeS001G034082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G034082F00AtanReduced q11EdgeS001G034082F00AtanRatio q11EdgeS001G034082F00AtanIndex q11EdgeS001G034082F00AtanSeries q11EdgeS001G034082F00AtanShifted
    q11EdgeS001G034082F00AtanIndex_exact q11EdgeS001G034082F00AtanRatio_exact q11EdgeS001G034082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082F00AtanSeries.lo = N3.frac (6961119150553824674537877563088087523055690317970710807577538732516826705942485767876648213440504173745703419065838644755643036386633507654637772189634435597023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11c766f931904277
  have hBridge5 : q11EdgeS001G034082F00AtanSeries.hi = N3.frac (6961119150694443912941605123269991240644768376053038585029766723298246553242195898299401255462699668766758945870847358139845518116577141245348632997798858865953) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af5a82086b0e23b4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6961119150553824674537877563088087523055690317970710807577538732516826705942485767876648213440504173745703419065838644755643036386633507654637772189634435597023 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6961119150553824674537877563088087523055690317970710807577538732516826705942485767876648213440504173745703419065838644755643036386633507654637772189634435597023 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G034082F00AtanSeries.lo) = N3.frac (6961119150553824674537877563088087523055690317970710807577538732516826705942485767876648213440504173745703419065838644755643036386633507654637772189634435597023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6961119150694443912941605123269991240644768376053038585029766723298246553242195898299401255462699668766758945870847358139845518116577141245348632997798858865953 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6961119150694443912941605123269991240644768376053038585029766723298246553242195898299401255462699668766758945870847358139845518116577141245348632997798858865953 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G034082F00AtanSeries.hi) = N3.frac (6961119150694443912941605123269991240644768376053038585029766723298246553242195898299401255462699668766758945870847358139845518116577141245348632997798858865953) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G034082F00AtanShifted.lo = N3.frac (6961119150553824674537877563088087523055690317970710807577538732516826705942485767876648213440504173745703419065838644755643036386633507654637772189634435597023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4e4fa8370e96820
  have hBridge17 : q11EdgeS001G034082F00AtanShifted.hi = N3.frac (6961119150694443912941605123269991240644768376053038585029766723298246553242195898299401255462699668766758945870847358139845518116577141245348632997798858865953) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ddd0fce7de45f91
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (6961119150553824674537877563088087523055690317970710807577538732516826705942485767876648213440504173745703419065838644755643036386633507654637772189634435597023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6961119150553824674537877563088087523055690317970710807577538732516826705942485767876648213440504173745703419065838644755643036386633507654637772189634435597023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G034082F00AtanSeries.lo) = q11EdgeS001G034082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (6961119150694443912941605123269991240644768376053038585029766723298246553242195898299401255462699668766758945870847358139845518116577141245348632997798858865953 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6961119150694443912941605123269991240644768376053038585029766723298246553242195898299401255462699668766758945870847358139845518116577141245348632997798858865953 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G034082F00AtanSeries.hi) = q11EdgeS001G034082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G034082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0c73fb7661683044 : q11EdgeS001G034082F00AtanPositive.lo = N3.frac (4499501784742879798421702392502897058164360066355930321476128114441536245296889902163654606756036207694209622366035474874556724170350327977955700207990314060898502958880374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ec22627b2f1c1790 : q11EdgeS001G034082F00AtanPositive.hi = N3.frac (4499501784745561897557612228064332032913304870772946945376197966765427080633863934503137582215374663603761381596439313307947975974635697311536027445725728829504183286504374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F00AtanPositive_exact : atanP q11EdgeS001G034082F00AtanMagnitude = q11EdgeS001G034082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G034082F00AtanMagnitude q11EdgeS001G034082F00AtanReduced q11EdgeS001G034082F00AtanShifted q11EdgeS001G034082F00AtanPositive
    q11EdgeS001G034082F00AtanReduced_exact q11EdgeS001G034082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082F00AtanMagnitude = N3.frac (27690901065595869449) (1247571390000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1247571390000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1247571389999999999 rfl
  have hInt7 : (1 : Int) * 1247571390000000000 < (27690901065595869449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26443329675595869448 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G034082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G034082F00AtanShifted.lo = N3.frac (6961119150553824674537877563088087523055690317970710807577538732516826705942485767876648213440504173745703419065838644755643036386633507654637772189634435597023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4e4fa8370e96820
  have hBridge24 : q11EdgeS001G034082F00AtanShifted.hi = N3.frac (6961119150694443912941605123269991240644768376053038585029766723298246553242195898299401255462699668766758945870847358139845518116577141245348632997798858865953) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ddd0fce7de45f91
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6961119150694443912941605123269991240644768376053038585029766723298246553242195898299401255462699668766758945870847358139845518116577141245348632997798858865953 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4499501784742879798421702392502897058164360066355930321476128114441536245296889902163654606756036207694209622366035474874556724170350327977955700207990314060898502958880374307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G034082F00AtanShifted.hi) = N3.frac (4499501784742879798421702392502897058164360066355930321476128114441536245296889902163654606756036207694209622366035474874556724170350327977955700207990314060898502958880374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6961119150553824674537877563088087523055690317970710807577538732516826705942485767876648213440504173745703419065838644755643036386633507654637772189634435597023 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4499501784745561897557612228064332032913304870772946945376197966765427080633863934503137582215374663603761381596439313307947975974635697311536027445725728829504183286504374749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G034082F00AtanShifted.lo) = N3.frac (4499501784745561897557612228064332032913304870772946945376197966765427080633863934503137582215374663603761381596439313307947975974635697311536027445725728829504183286504374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G034082F00AtanPositive.lo = N3.frac (4499501784742879798421702392502897058164360066355930321476128114441536245296889902163654606756036207694209622366035474874556724170350327977955700207990314060898502958880374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c73fb7661683044
  have hBridge46 : q11EdgeS001G034082F00AtanPositive.hi = N3.frac (4499501784745561897557612228064332032913304870772946945376197966765427080633863934503137582215374663603761381596439313307947975974635697311536027445725728829504183286504374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec22627b2f1c1790
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4499501784742879798421702392502897058164360066355930321476128114441536245296889902163654606756036207694209622366035474874556724170350327977955700207990314060898502958880374307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4499501784742879798421702392502897058164360066355930321476128114441536245296889902163654606756036207694209622366035474874556724170350327977955700207990314060898502958880374307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G034082F00AtanShifted.hi) = q11EdgeS001G034082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4499501784745561897557612228064332032913304870772946945376197966765427080633863934503137582215374663603761381596439313307947975974635697311536027445725728829504183286504374749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4499501784745561897557612228064332032913304870772946945376197966765427080633863934503137582215374663603761381596439313307947975974635697311536027445725728829504183286504374749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G034082F00AtanShifted.lo) = q11EdgeS001G034082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G034082F00AtanValue_exact : atanI q11EdgeS001G034082F00AtanArgument = q11EdgeS001G034082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G034082F00AtanArgument q11EdgeS001G034082F00AtanMagnitude q11EdgeS001G034082F00AtanPositive q11EdgeS001G034082F00AtanValue
    q11EdgeS001G034082F00AtanMagnitude_exact q11EdgeS001G034082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082F00AtanArgument = N3.frac (27690901065595869449) (1247571390000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1247571390000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1247571389999999999 rfl
  have hInt7 : (0 : Int) * 1247571390000000000 ≤ (27690901065595869449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27690901065595869449 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G034082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G034082F00AtanPositive.lo = N3.frac (4499501784742879798421702392502897058164360066355930321476128114441536245296889902163654606756036207694209622366035474874556724170350327977955700207990314060898502958880374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c73fb7661683044
  have hBridge10 : q11EdgeS001G034082F00AtanPositive.hi = N3.frac (4499501784745561897557612228064332032913304870772946945376197966765427080633863934503137582215374663603761381596439313307947975974635697311536027445725728829504183286504374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec22627b2f1c1790
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1677605479835 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4499501784742879798421702392502897058164360066355930321476128114441536245296889902163654606756036207694209622366035474874556724170350327977955700207990314060898502958880374307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2068158789192743883872807107439306851147577363141745424944771786111569855416464905012389478571784486067804587054999531570128550328112234839625435034900117440112748749737951232 rfl
  have hInt13 : (4499501784742879798421702392502897058164360066355930321476128114441536245296889902163654606756036207694209622366035474874556724170350327977955700207990314060898502958880374307 : Int) * 1099511627776 < ((1677605479835 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 880838809460890326822075490432677225084395456138451643900725407406237081764506401481948547604622569109429226675519336402075276094075915762118235470368720959887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G034082F00AtanPositive.lo) = N3.frac (1677605479835) 1099511627776 := root129_rdn_cert (1677605479835 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1677605479837 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4499501784745561897557612228064332032913304870772946945376197966765427080633863934503137582215374663603761381596439313307947975974635697311536027445725728829504183286504374749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2068160377319936026099784446157081617847507401879337244844423327678462694062885380055138409621038848836328199061005686806028132292182023451097388761773237945878453218101428223 rfl
  have hInt17 : (4499501784745561897557612228064332032913304870772946945376197966765427080633863934503137582215374663603761381596439313307947975974635697311536027445725728829504183286504374749 : Int) * 1099511627776 ≤ (1677605479837 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 880837221333698184595098151714902458384465417400859824001073865839344243118085926439199616555368206340905614669513181166175694130006127150646281743495600454121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G034082F00AtanPositive.hi) = N3.frac (1677605479837) 1099511627776 := root129_rup_cert (1677605479837 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G034082F00AtanValue.lo = N3.frac (1677605479835) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G034082F00AtanValue.hi = N3.frac (1677605479837) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1677605479835 : Int) * 1099511627776 = (1677605479835 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G034082F00AtanPositive.lo) = q11EdgeS001G034082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1677605479837 : Int) * 1099511627776 = (1677605479837 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G034082F00AtanPositive.hi) = q11EdgeS001G034082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G034082F00 : EV := ⟨⟨((426338966937 : Rat) / 1099511627776), ((213169483471 : Rat) / 549755813888)⟩, ⟨((18297522423 : Rat) / 17179869184), ((1171041435073 : Rat) / 1099511627776)⟩, ⟨((1677605479835 : Rat) / 1099511627776), ((1677605479837 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G034082F00AtU_exact : edge q11EdgeS001G034082F00U q11EdgeS001G034082Y = q11EdgeS001G034082F00 := by
  refine q11Edge082_exact q11EdgeS001G034082F00U q11EdgeS001G034082Y q11EdgeS001G034082F00LogArgument q11EdgeS001G034082F00AtanArgument q11EdgeS001G034082F00LogValue q11EdgeS001G034082F00AtanValue q11EdgeS001G034082F00
    q11EdgeS001G034082F00LogArgument_exact q11EdgeS001G034082F00AtanArgument_exact q11EdgeS001G034082F00LogValue_exact q11EdgeS001G034082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082F00U = N3.frac (581508922377513258429) (200654437900266605000) := rfl
  have hBridge5 : q11EdgeS001G034082Y = N3.frac (5239799838000000) (40130887580053321) := rfl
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
  have hInt17 : 0 < (200654437900266605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200654437900266604999 rfl
  have hInt18 : (0 : Int) * 200654437900266605000 ≤ (581508922377513258429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 581508922377513258429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G034082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40130887580053321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40130887580053320 rfl
  have hInt22 : (0 : Int) * 40130887580053321 ≤ (5239799838000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5239799838000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G034082F00LogValue.lo = N3.frac (18297522423) (8589934592) := rfl
  have hBridge25 : q11EdgeS001G034082F00LogValue.hi = N3.frac (1171041435073) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (18297522423 : Int) * (17179869184 : Int) = (18297522423 : Int) * 2 * 8589934592 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F00LogValue.lo) = N3.frac (18297522423) (17179869184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1171041435073 : Int) * (1099511627776 : Int) = (1171041435073 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F00LogValue.hi) = N3.frac (1171041435073) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G034082F00AtanValue.lo = N3.frac (1677605479835) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G034082F00AtanValue.hi = N3.frac (1677605479837) (1099511627776) := rfl
  have hInt38 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((18297522423 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (1117653239 : Int) * 17179869184 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F00LogValue.lo) - (1 : Rat)) = N3.frac (1117653239) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3447216994315631912623800320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (581508922377513258429 : Int) * (1117653239 : Int) * (3447216994315631912623800320000 : Int) = (649925330602627274048615901531 : Int) * 200654437900266605000 * 17179869184 := rfl
  have hBridge47 : (q11EdgeS001G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F00LogValue.lo) - (1 : Rat))) = N3.frac (649925330602627274048615901531) (3447216994315631912623800320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (344721699431563191262380032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5239799838000000 : Int) * (1677605479835 : Int) * (344721699431563191262380032 : Int) = (68674350948963634896328125 : Int) * 40130887580053321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G034082Y * q11EdgeS001G034082F00AtanValue.lo) = N3.frac (68674350948963634896328125) (344721699431563191262380032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3447216994315631912623800320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (344721699431563191262380032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3447216994315631912623800320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((649925330602627274048615901531 : Int) * 344721699431563191262380032 + (68674350948963634896328125 : Int) * 3447216994315631912623800320000) * (3447216994315631912623800320000 : Int) = (1336668840092263623011897151531 : Int) * 3447216994315631912623800320000 * 344721699431563191262380032 := rfl
  have hBridge57 : ((q11EdgeS001G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082F00AtanValue.lo)) = N3.frac (1336668840092263623011897151531) (3447216994315631912623800320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1171041435073 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (71529807297 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F00LogValue.hi) - (1 : Rat)) = N3.frac (71529807297) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (220621887636200442407923220480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (581508922377513258429 : Int) * (71529807297 : Int) * (220621887636200442407923220480000 : Int) = (41595221159149654461488930956413 : Int) * 200654437900266605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F00LogValue.hi) - (1 : Rat))) = N3.frac (41595221159149654461488930956413) (220621887636200442407923220480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (344721699431563191262380032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5239799838000000 : Int) * (1677605479837 : Int) * (344721699431563191262380032 : Int) = (68674350949045506768796875 : Int) * 40130887580053321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G034082Y * q11EdgeS001G034082F00AtanValue.hi) = N3.frac (68674350949045506768796875) (344721699431563191262380032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (220621887636200442407923220480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (344721699431563191262380032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (220621887636200442407923220480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((41595221159149654461488930956413 : Int) * 344721699431563191262380032 + (68674350949045506768796875 : Int) * 220621887636200442407923220480000) * (220621887636200442407923220480000 : Int) = (85546805766538778793518930956413 : Int) * 220621887636200442407923220480000 * 344721699431563191262380032 := rfl
  have hBridge77 : ((q11EdgeS001G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082F00AtanValue.hi)) = N3.frac (85546805766538778793518930956413) (220621887636200442407923220480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3447216994315631912623800320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (426338966937 : Int) * 3447216994315631912623800320000 ≤ (1336668840092263623011897151531 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3105915223941771345977520685056 rfl
  have hInt80 : (1336668840092263623011897151531 : Int) * 1099511627776 < ((426338966937 : Int)+1) * 3447216994315631912623800320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341301770373860566646279634943 rfl
  have hBridge81 : (rdn ((q11EdgeS001G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082F00AtanValue.lo))) = N3.frac (426338966937) 1099511627776 := root129_rdn_cert (426338966937 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (220621887636200442407923220480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((426338966942 : Int)-1) * 220621887636200442407923220480000 < (85546805766538778793518930956413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13279054088036842268039984447487 rfl
  have hInt84 : (85546805766538778793518930956413 : Int) * 1099511627776 ≤ (426338966942 : Int) * 220621887636200442407923220480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 207342833548163600139883236032512 rfl
  have hBridge85 : (rup ((q11EdgeS001G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082F00AtanValue.hi))) = N3.frac (426338966942) 1099511627776 := root129_rup_cert (426338966942 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G034082F00.g.lo = N3.frac (426338966937) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (426338966937 : Int) * 1099511627776 = (426338966937 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082F00AtanValue.lo))) = q11EdgeS001G034082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G034082F00.g.hi = N3.frac (213169483471) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (426338966942 : Int) * 549755813888 = (213169483471 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082F00AtanValue.hi))) = q11EdgeS001G034082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G034082F00.l.lo = N3.frac (18297522423) (17179869184) := rfl
  have hInt97 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (18297522423 : Int) * 17179869184 = (18297522423 : Int) * 17179869184 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F00LogValue.lo) = q11EdgeS001G034082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G034082F00.l.hi = N3.frac (1171041435073) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1171041435073 : Int) * 1099511627776 = (1171041435073 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F00LogValue.hi) = q11EdgeS001G034082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G034082F00.a.lo = N3.frac (1677605479835) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1677605479835 : Int) * 1099511627776 = (1677605479835 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G034082F00AtanValue.lo = q11EdgeS001G034082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G034082F00.a.hi = N3.frac (1677605479837) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1677605479837 : Int) * 1099511627776 = (1677605479837 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G034082F00AtanValue.hi = q11EdgeS001G034082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G034082F00_exact : edge (q11EdgeS001G034082X + frequencyEdge 0) q11EdgeS001G034082Y = q11EdgeS001G034082F00 := by
  rw [q11EdgeS001G034082F00U_exact]
  exact q11EdgeS001G034082F00AtU_exact

end Li2Lean.P0.Q11Data
end
