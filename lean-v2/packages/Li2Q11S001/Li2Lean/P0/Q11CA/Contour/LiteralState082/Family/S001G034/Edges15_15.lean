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
def q11EdgeS001G034082E2U : Rat := ((79872827626846745929 : Rat) / 200654437900266605000)
def q11EdgeS001G034082E2LogArgument : Rat := ((7066056151665593435236785447776278073041 : Rat) / 40262203449071947362832730078226025000000)
def q11EdgeS001G034082E2AtanArgument : Rat := ((79872827626846745929 : Rat) / 26198999190000000000)
theorem q11EdgeS001G034082E2U_exact : q11EdgeS001G034082X - 2 = q11EdgeS001G034082E2U := by
  have hBridge1 : q11EdgeS001G034082X = N3.frac (481181703427379955929) (200654437900266605000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481181703427379955929 : Int) * 1 - (2 : Int) * 200654437900266605000) * (200654437900266605000 : Int) = (79872827626846745929 : Int) * 200654437900266605000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G034082X - (2 : Rat)) = N3.frac (79872827626846745929) (200654437900266605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G034082E2U = N3.frac (79872827626846745929) (200654437900266605000) := rfl
  have hInt9 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (79872827626846745929 : Int) * 200654437900266605000 = (79872827626846745929 : Int) * 200654437900266605000 := rfl
  have hBridge12 : (q11EdgeS001G034082X - (2 : Rat)) = q11EdgeS001G034082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G034082E2LogArgument_exact : q11EdgeS001G034082E2U ^ 2 + q11EdgeS001G034082Y ^ 2 = q11EdgeS001G034082E2LogArgument := by
  have hBridge1 : q11EdgeS001G034082E2U = N3.frac (79872827626846745929) (200654437900266605000) := rfl
  have hInt2 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79872827626846745929 : Int) * (79872827626846745929 : Int) * (40262203449071947362832730078226025000000 : Int) = (6379668593107972779136785447776278073041 : Int) * 200654437900266605000 * 200654437900266605000 := rfl
  have hBridge6 : (q11EdgeS001G034082E2U * q11EdgeS001G034082E2U) = N3.frac (6379668593107972779136785447776278073041) (40262203449071947362832730078226025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082E2U ^ 2) = (q11EdgeS001G034082E2U * q11EdgeS001G034082E2U) := pow_two q11EdgeS001G034082E2U
  have hBridge8 : (q11EdgeS001G034082E2U ^ 2) = N3.frac (6379668593107972779136785447776278073041) (40262203449071947362832730078226025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((6379668593107972779136785447776278073041 : Int) * 1610488137962877894513309203129041 + (27455502342304826244000000000000 : Int) * 40262203449071947362832730078226025000000) * (40262203449071947362832730078226025000000 : Int) = (7066056151665593435236785447776278073041 : Int) * 40262203449071947362832730078226025000000 * 1610488137962877894513309203129041 := rfl
  have hBridge21 : ((q11EdgeS001G034082E2U ^ 2) + (q11EdgeS001G034082Y ^ 2)) = N3.frac (7066056151665593435236785447776278073041) (40262203449071947362832730078226025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G034082E2LogArgument = N3.frac (7066056151665593435236785447776278073041) (40262203449071947362832730078226025000000) := rfl
  have hInt23 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7066056151665593435236785447776278073041 : Int) * 40262203449071947362832730078226025000000 = (7066056151665593435236785447776278073041 : Int) * 40262203449071947362832730078226025000000 := rfl
  have hBridge26 : ((q11EdgeS001G034082E2U ^ 2) + (q11EdgeS001G034082Y ^ 2)) = q11EdgeS001G034082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G034082E2AtanArgument_exact : q11EdgeS001G034082E2U / q11EdgeS001G034082Y = q11EdgeS001G034082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G034082E2U = N3.frac (79872827626846745929) (200654437900266605000) := rfl
  have hBridge2 : q11EdgeS001G034082Y = N3.frac (5239799838000000) (40130887580053321) := rfl
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5239799838000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (79872827626846745929 : Int) * 40130887580053321 * (26198999190000000000 : Int) = (79872827626846745929 : Int) * 200654437900266605000 * (5239799838000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G034082E2U / q11EdgeS001G034082Y) = N3.frac (79872827626846745929) (26198999190000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G034082E2AtanArgument = N3.frac (79872827626846745929) (26198999190000000000) := rfl
  have hInt10 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79872827626846745929 : Int) * 26198999190000000000 = (79872827626846745929 : Int) * 26198999190000000000 := rfl
  have hBridge13 : (q11EdgeS001G034082E2U / q11EdgeS001G034082Y) = q11EdgeS001G034082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G034082E2LogK : Int := -2
def q11EdgeS001G034082E2LogDown : Rat := ((771861471625 : Rat) / 1099511627776)
def q11EdgeS001G034082E2LogUp : Rat := ((385930735813 : Rat) / 549755813888)
def q11EdgeS001G034082E2LogY : Rat := ((-327650156151 : Rat) / 1871373099401)
theorem q11EdgeS001G034082E2LogK_exact : logRed q11EdgeS001G034082E2LogArgument = q11EdgeS001G034082E2LogK := by
  have hBridge1 : q11EdgeS001G034082E2LogArgument = N3.frac (7066056151665593435236785447776278073041) (40262203449071947362832730078226025000000) := rfl
  have hInt2 : (40262203449071947362832730078226025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11510602420949371007854610312627839535439 : Int) * 7066056151665593435236785447776278073041 + (2020122002234851734827502819321652053262 : Int) * 40262203449071947362832730078226025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G034082E2LogArgument.num = (7066056151665593435236785447776278073041 : Int) ∧ q11EdgeS001G034082E2LogArgument.den = (40262203449071947362832730078226025000000 : Nat) := N3.canonical hInt2 (-11510602420949371007854610312627839535439) (2020122002234851734827502819321652053262) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 7066056151665593435236785447776278073041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7066056151665593435236785447776278073041 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7066056151665593435236785447776278073041 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40262203449071947362832730078226025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40262203449071947362832730078226025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40262203449071947362832730078226025000000 = 134 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10065550862267986840708182519556506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7066056151665593435236785447776278073041 : Int) * 4 * (10065550862267986840708182519556506250000 : Int) = (7066056151665593435236785447776278073041 : Int) * 40262203449071947362832730078226025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G034082E2LogArgument / pow2z (-2 : Int)) = N3.frac (7066056151665593435236785447776278073041) (10065550862267986840708182519556506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (10065550862267986840708182519556506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10065550862267986840708182519556506249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (7066056151665593435236785447776278073041 : Int) * 3 ≤ (4 : Int) * 10065550862267986840708182519556506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19064034994075167057122373734897190780877 rfl
  have hBridge43 : (q11EdgeS001G034082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (10065550862267986840708182519556506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10065550862267986840708182519556506249999 rfl
  have hInt46 : (2 : Int) * 10065550862267986840708182519556506250000 ≤ (7066056151665593435236785447776278073041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1067066730460806624293991304215821719123 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G034082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (132 : Int) - 134 = -2 := rfl
  have he : (Nat.log2 q11EdgeS001G034082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G034082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7066056151665593435236785447776278073041 : Int) - (Nat.log2 40262203449071947362832730078226025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS001G034082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS001G034082E2LogDown_exact : rdn (q11EdgeS001G034082E2LogArgument / pow2z q11EdgeS001G034082E2LogK) = q11EdgeS001G034082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G034082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G034082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G034082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G034082E2LogArgument = N3.frac (7066056151665593435236785447776278073041) (40262203449071947362832730078226025000000) := rfl
  have hInt11 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10065550862267986840708182519556506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7066056151665593435236785447776278073041 : Int) * 4 * (10065550862267986840708182519556506250000 : Int) = (7066056151665593435236785447776278073041 : Int) * 40262203449071947362832730078226025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G034082E2LogArgument / pow2z q11EdgeS001G034082E2LogK) = N3.frac (7066056151665593435236785447776278073041) (10065550862267986840708182519556506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (10065550862267986840708182519556506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (771861471625 : Int) * 10065550862267986840708182519556506250000 ≤ (7066056151665593435236785447776278073041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7998963595065386954179287099616376136816 rfl
  have hInt19 : (7066056151665593435236785447776278073041 : Int) * 1099511627776 < ((771861471625 : Int)+1) * 10065550862267986840708182519556506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2066587267202599886528895419940130113183 rfl
  have hBridge20 : (rdn (q11EdgeS001G034082E2LogArgument / pow2z q11EdgeS001G034082E2LogK)) = N3.frac (771861471625) 1099511627776 := root129_rdn_cert (771861471625 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G034082E2LogDown = N3.frac (771861471625) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (771861471625 : Int) * 1099511627776 = (771861471625 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G034082E2LogArgument / pow2z q11EdgeS001G034082E2LogK)) = q11EdgeS001G034082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G034082E2LogUp_exact : rup (q11EdgeS001G034082E2LogArgument / pow2z q11EdgeS001G034082E2LogK) = q11EdgeS001G034082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS001G034082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G034082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G034082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G034082E2LogArgument = N3.frac (7066056151665593435236785447776278073041) (40262203449071947362832730078226025000000) := rfl
  have hInt18 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10065550862267986840708182519556506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7066056151665593435236785447776278073041 : Int) * 4 * (10065550862267986840708182519556506250000 : Int) = (7066056151665593435236785447776278073041 : Int) * 40262203449071947362832730078226025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G034082E2LogArgument / pow2z q11EdgeS001G034082E2LogK) = N3.frac (7066056151665593435236785447776278073041) (10065550862267986840708182519556506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (10065550862267986840708182519556506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((771861471626 : Int)-1) * 10065550862267986840708182519556506250000 < (7066056151665593435236785447776278073041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7998963595065386954179287099616376136815 rfl
  have hInt26 : (7066056151665593435236785447776278073041 : Int) * 1099511627776 ≤ (771861471626 : Int) * 10065550862267986840708182519556506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2066587267202599886528895419940130113184 rfl
  have hBridge27 : (rup (q11EdgeS001G034082E2LogArgument / pow2z q11EdgeS001G034082E2LogK)) = N3.frac (771861471626) 1099511627776 := root129_rup_cert (771861471626 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G034082E2LogUp = N3.frac (385930735813) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (771861471626 : Int) * 549755813888 = (385930735813 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G034082E2LogArgument / pow2z q11EdgeS001G034082E2LogK)) = q11EdgeS001G034082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G034082E2LogY_exact : logCoordinate q11EdgeS001G034082E2LogDown = q11EdgeS001G034082E2LogY := by
  have hBridge1 : q11EdgeS001G034082E2LogDown = N3.frac (771861471625) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((771861471625 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-327650156151 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G034082E2LogDown - (1 : Rat)) = N3.frac (-327650156151) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((771861471625 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1871373099401 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G034082E2LogDown + (1 : Rat)) = N3.frac (1871373099401) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1871373099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1871373099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-327650156151 : Int) * 1099511627776 * (1871373099401 : Int) = (-327650156151 : Int) * 1099511627776 * (1871373099401 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G034082E2LogDown - (1 : Rat)) / (q11EdgeS001G034082E2LogDown + (1 : Rat))) = N3.frac (-327650156151) (1871373099401) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G034082E2LogDown = ((q11EdgeS001G034082E2LogDown - (1 : Rat)) / (q11EdgeS001G034082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G034082E2LogDown = N3.frac (-327650156151) (1871373099401) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G034082E2LogY = N3.frac (-327650156151) (1871373099401) := rfl
  have hInt23 : (1871373099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1871373099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-327650156151 : Int) * 1871373099401 = (-327650156151 : Int) * 1871373099401 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G034082E2LogDown = q11EdgeS001G034082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G034082E2LogH0 : Rat := ((204909638465386329179888579269940514027237742039922960294463009134433906633246659496948380307259690887580851711927640435441612 : Rat) / 202798413156814891388750973628069422589335207853198416933508722868764180769387255127359004223758740788371515336651874469690385)
def q11EdgeS001G034082E2LogH1 : Rat := ((58997699782316843007973349678791872587968606185203922651654894684468025622701754962923018765224294881 : Rat) / 173726088936303544761168837669975475811049327150091093221606506450024342627111468621339575663400857155)
def q11EdgeS001G034082E2LogH2 : Rat := ((3381327607708253657915274844553019294904505424886120523987582500610634907232 : Rat) / 16535716706886233717780163820176465318398134537690207112848867575817738614385)
def q11EdgeS001G034082E2LogH3 : Rat := ((138204136899365466697142352083447278164293618066071 : Rat) / 944348411978522996891641640403738513332053112935277)
def q11EdgeS001G034082E2LogH4 : Rat := ((39488601672210727440360020 : Rat) / 346701690439008797629321299)
def q11EdgeS001G034082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G034082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G034082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G034082E2LogP1 : Rat := ((107354624825774683134801 : Rat) / 3502037277161705026558801)
def q11EdgeS001G034082E2LogP2 : Rat := ((11525015471482837915215232646028995104337309601 : Rat) / 12264265090630168790800540784464136536779910557601)
def q11EdgeS001G034082E2LogP3 : Rat := ((1237263712052288785928294809735565511378745858396993353898405154524401 : Rat) / 42949913524379827838390035896562247580254894903091447046360695002123996401)
def q11EdgeS001G034082E2LogP4 : Rat := ((132825981617918780726915017533066262773284975851447184892968614989964399962036164774926779201 : Rat) / 150412198213249822304042283696948463905670413116961985473252386536817612664165773698129502738875201)
def q11EdgeS001G034082E2LogP5 : Rat := ((14259483423706915250082191809807563939187312265460159480536168132032870874353969573012126089487739914741673046074001 : Rat) / 526749125082636081529223308124855643089182358060255628398723955503283586413992870460672738243529196852913026848446427194001)
def q11EdgeS001G034082E2LogP6 : Rat := ((1530821493161408978749964921381374087362779714867567098211759573080665075756723738633902424457069900271260036463497968289118838600504408801 : Rat) / 1844695071751705244201864047468024732136871360193237034544144248228679316520370447251146427079886098538227975974242995483729392660228750711460952801)
theorem q11EdgeS001G034082E2LogH6_exact : hsum (q11EdgeS001G034082E2LogY ^ 2) 6 0 = q11EdgeS001G034082E2LogH6 := by
  have hBridge1 : q11EdgeS001G034082E2LogY = N3.frac (-327650156151) (1871373099401) := rfl
  have hInt2 : (1871373099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1871373099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3502037277161705026558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-327650156151 : Int) * (-327650156151 : Int) * (3502037277161705026558801 : Int) = (107354624825774683134801 : Int) * 1871373099401 * 1871373099401 := rfl
  have hBridge6 : (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogY) = N3.frac (107354624825774683134801) (3502037277161705026558801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082E2LogY ^ 2) = (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogY) := pow_two q11EdgeS001G034082E2LogY
  have hBridge8 : (q11EdgeS001G034082E2LogY ^ 2) = N3.frac (107354624825774683134801) (3502037277161705026558801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G034082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G034082E2LogH5_exact : hsum (q11EdgeS001G034082E2LogY ^ 2) 5 1 = q11EdgeS001G034082E2LogH5 := by
  have hBridge1 : q11EdgeS001G034082E2LogY = N3.frac (-327650156151) (1871373099401) := rfl
  have hInt2 : (1871373099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1871373099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3502037277161705026558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-327650156151 : Int) * (-327650156151 : Int) * (3502037277161705026558801 : Int) = (107354624825774683134801 : Int) * 1871373099401 * 1871373099401 := rfl
  have hBridge6 : (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogY) = N3.frac (107354624825774683134801) (3502037277161705026558801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082E2LogY ^ 2) = (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogY) := pow_two q11EdgeS001G034082E2LogY
  have hBridge8 : (q11EdgeS001G034082E2LogY ^ 2) = N3.frac (107354624825774683134801) (3502037277161705026558801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3502037277161705026558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107354624825774683134801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3502037277161705026558801 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G034082E2LogY ^ 2) * q11EdgeS001G034082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G034082E2LogY ^ 2) * q11EdgeS001G034082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G034082E2LogY ^ 2) * q11EdgeS001G034082E2LogH6)) = q11EdgeS001G034082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082E2LogY ^ 2) 5 0 q11EdgeS001G034082E2LogH6 q11EdgeS001G034082E2LogH5 q11EdgeS001G034082E2LogH6_exact hBridge32
theorem q11EdgeS001G034082E2LogH4_exact : hsum (q11EdgeS001G034082E2LogY ^ 2) 4 2 = q11EdgeS001G034082E2LogH4 := by
  have hBridge1 : q11EdgeS001G034082E2LogY = N3.frac (-327650156151) (1871373099401) := rfl
  have hInt2 : (1871373099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1871373099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3502037277161705026558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-327650156151 : Int) * (-327650156151 : Int) * (3502037277161705026558801 : Int) = (107354624825774683134801 : Int) * 1871373099401 * 1871373099401 := rfl
  have hBridge6 : (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogY) = N3.frac (107354624825774683134801) (3502037277161705026558801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082E2LogY ^ 2) = (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogY) := pow_two q11EdgeS001G034082E2LogY
  have hBridge8 : (q11EdgeS001G034082E2LogY ^ 2) = N3.frac (107354624825774683134801) (3502037277161705026558801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082E2LogH4 = N3.frac (39488601672210727440360020) (346701690439008797629321299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3502037277161705026558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38522410048778755292146811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107354624825774683134801 : Int) * (1 : Int) * (38522410048778755292146811 : Int) = (107354624825774683134801 : Int) * 3502037277161705026558801 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G034082E2LogY ^ 2) * q11EdgeS001G034082E2LogH5) = N3.frac (107354624825774683134801) (38522410048778755292146811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38522410048778755292146811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (346701690439008797629321299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38522410048778755292146811 + (107354624825774683134801 : Int) * 9) * (346701690439008797629321299 : Int) = (39488601672210727440360020 : Int) * 9 * 38522410048778755292146811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G034082E2LogY ^ 2) * q11EdgeS001G034082E2LogH5)) = N3.frac (39488601672210727440360020) (346701690439008797629321299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (346701690439008797629321299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (346701690439008797629321299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39488601672210727440360020 : Int) * 346701690439008797629321299 = (39488601672210727440360020 : Int) * 346701690439008797629321299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G034082E2LogY ^ 2) * q11EdgeS001G034082E2LogH5)) = q11EdgeS001G034082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082E2LogY ^ 2) 4 1 q11EdgeS001G034082E2LogH5 q11EdgeS001G034082E2LogH4 q11EdgeS001G034082E2LogH5_exact hBridge32
theorem q11EdgeS001G034082E2LogH3_exact : hsum (q11EdgeS001G034082E2LogY ^ 2) 3 3 = q11EdgeS001G034082E2LogH3 := by
  have hBridge1 : q11EdgeS001G034082E2LogY = N3.frac (-327650156151) (1871373099401) := rfl
  have hInt2 : (1871373099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1871373099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3502037277161705026558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-327650156151 : Int) * (-327650156151 : Int) * (3502037277161705026558801 : Int) = (107354624825774683134801 : Int) * 1871373099401 * 1871373099401 := rfl
  have hBridge6 : (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogY) = N3.frac (107354624825774683134801) (3502037277161705026558801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082E2LogY ^ 2) = (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogY) := pow_two q11EdgeS001G034082E2LogY
  have hBridge8 : (q11EdgeS001G034082E2LogY ^ 2) = N3.frac (107354624825774683134801) (3502037277161705026558801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082E2LogH3 = N3.frac (138204136899365466697142352083447278164293618066071) (944348411978522996891641640403738513332053112935277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082E2LogH4 = N3.frac (39488601672210727440360020) (346701690439008797629321299) := rfl
  have hInt19 : (3502037277161705026558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (346701690439008797629321299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (134906915996931856698805948629105501904579016133611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107354624825774683134801 : Int) * (39488601672210727440360020 : Int) * (134906915996931856698805948629105501904579016133611 : Int) = (471031557490515714048057636334539465673514561780 : Int) * 3502037277161705026558801 * 346701690439008797629321299 := rfl
  have hBridge23 : ((q11EdgeS001G034082E2LogY ^ 2) * q11EdgeS001G034082E2LogH4) = N3.frac (471031557490515714048057636334539465673514561780) (134906915996931856698805948629105501904579016133611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (134906915996931856698805948629105501904579016133611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (944348411978522996891641640403738513332053112935277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 134906915996931856698805948629105501904579016133611 + (471031557490515714048057636334539465673514561780 : Int) * 7) * (944348411978522996891641640403738513332053112935277 : Int) = (138204136899365466697142352083447278164293618066071 : Int) * 7 * 134906915996931856698805948629105501904579016133611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G034082E2LogY ^ 2) * q11EdgeS001G034082E2LogH4)) = N3.frac (138204136899365466697142352083447278164293618066071) (944348411978522996891641640403738513332053112935277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (944348411978522996891641640403738513332053112935277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (944348411978522996891641640403738513332053112935277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (138204136899365466697142352083447278164293618066071 : Int) * 944348411978522996891641640403738513332053112935277 = (138204136899365466697142352083447278164293618066071 : Int) * 944348411978522996891641640403738513332053112935277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G034082E2LogY ^ 2) * q11EdgeS001G034082E2LogH4)) = q11EdgeS001G034082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082E2LogY ^ 2) 3 2 q11EdgeS001G034082E2LogH4 q11EdgeS001G034082E2LogH3 q11EdgeS001G034082E2LogH4_exact hBridge32
theorem q11EdgeS001G034082E2LogH2_exact : hsum (q11EdgeS001G034082E2LogY ^ 2) 2 4 = q11EdgeS001G034082E2LogH2 := by
  have hBridge1 : q11EdgeS001G034082E2LogY = N3.frac (-327650156151) (1871373099401) := rfl
  have hInt2 : (1871373099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1871373099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3502037277161705026558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-327650156151 : Int) * (-327650156151 : Int) * (3502037277161705026558801 : Int) = (107354624825774683134801 : Int) * 1871373099401 * 1871373099401 := rfl
  have hBridge6 : (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogY) = N3.frac (107354624825774683134801) (3502037277161705026558801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082E2LogY ^ 2) = (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogY) := pow_two q11EdgeS001G034082E2LogY
  have hBridge8 : (q11EdgeS001G034082E2LogY ^ 2) = N3.frac (107354624825774683134801) (3502037277161705026558801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082E2LogH2 = N3.frac (3381327607708253657915274844553019294904505424886120523987582500610634907232) (16535716706886233717780163820176465318398134537690207112848867575817738614385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082E2LogH3 = N3.frac (138204136899365466697142352083447278164293618066071) (944348411978522996891641640403738513332053112935277) := rfl
  have hInt19 : (3502037277161705026558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (944348411978522996891641640403738513332053112935277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3307143341377246743556032764035293063679626907538041422569773515163547722877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107354624825774683134801 : Int) * (138204136899365466697142352083447278164293618066071 : Int) * (3307143341377246743556032764035293063679626907538041422569773515163547722877 : Int) = (14836853266201382871848416103545246244975703469615820283561797089417436871 : Int) * 3502037277161705026558801 * 944348411978522996891641640403738513332053112935277 := rfl
  have hBridge23 : ((q11EdgeS001G034082E2LogY ^ 2) * q11EdgeS001G034082E2LogH3) = N3.frac (14836853266201382871848416103545246244975703469615820283561797089417436871) (3307143341377246743556032764035293063679626907538041422569773515163547722877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3307143341377246743556032764035293063679626907538041422569773515163547722877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16535716706886233717780163820176465318398134537690207112848867575817738614385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3307143341377246743556032764035293063679626907538041422569773515163547722877 + (14836853266201382871848416103545246244975703469615820283561797089417436871 : Int) * 5) * (16535716706886233717780163820176465318398134537690207112848867575817738614385 : Int) = (3381327607708253657915274844553019294904505424886120523987582500610634907232 : Int) * 5 * 3307143341377246743556032764035293063679626907538041422569773515163547722877 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G034082E2LogY ^ 2) * q11EdgeS001G034082E2LogH3)) = N3.frac (3381327607708253657915274844553019294904505424886120523987582500610634907232) (16535716706886233717780163820176465318398134537690207112848867575817738614385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16535716706886233717780163820176465318398134537690207112848867575817738614385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16535716706886233717780163820176465318398134537690207112848867575817738614385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3381327607708253657915274844553019294904505424886120523987582500610634907232 : Int) * 16535716706886233717780163820176465318398134537690207112848867575817738614385 = (3381327607708253657915274844553019294904505424886120523987582500610634907232 : Int) * 16535716706886233717780163820176465318398134537690207112848867575817738614385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G034082E2LogY ^ 2) * q11EdgeS001G034082E2LogH3)) = q11EdgeS001G034082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082E2LogY ^ 2) 2 3 q11EdgeS001G034082E2LogH3 q11EdgeS001G034082E2LogH2 q11EdgeS001G034082E2LogH3_exact hBridge32
theorem q11EdgeS001G034082E2LogH1_exact : hsum (q11EdgeS001G034082E2LogY ^ 2) 1 5 = q11EdgeS001G034082E2LogH1 := by
  have hBridge1 : q11EdgeS001G034082E2LogY = N3.frac (-327650156151) (1871373099401) := rfl
  have hInt2 : (1871373099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1871373099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3502037277161705026558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-327650156151 : Int) * (-327650156151 : Int) * (3502037277161705026558801 : Int) = (107354624825774683134801 : Int) * 1871373099401 * 1871373099401 := rfl
  have hBridge6 : (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogY) = N3.frac (107354624825774683134801) (3502037277161705026558801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082E2LogY ^ 2) = (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogY) := pow_two q11EdgeS001G034082E2LogY
  have hBridge8 : (q11EdgeS001G034082E2LogY ^ 2) = N3.frac (107354624825774683134801) (3502037277161705026558801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082E2LogH1 = N3.frac (58997699782316843007973349678791872587968606185203922651654894684468025622701754962923018765224294881) (173726088936303544761168837669975475811049327150091093221606506450024342627111468621339575663400857155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082E2LogH2 = N3.frac (3381327607708253657915274844553019294904505424886120523987582500610634907232) (16535716706886233717780163820176465318398134537690207112848867575817738614385) := rfl
  have hInt19 : (3502037277161705026558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16535716706886233717780163820176465318398134537690207112848867575817738614385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57908696312101181587056279223325158603683109050030364407202168816674780875703822873779858554466952385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107354624825774683134801 : Int) * (3381327607708253657915274844553019294904505424886120523987582500610634907232 : Int) * (57908696312101181587056279223325158603683109050030364407202168816674780875703822873779858554466952385 : Int) = (363001156738553806972356818488904661428499045057852748150908622597748248999310696381053403585780832 : Int) * 3502037277161705026558801 * 16535716706886233717780163820176465318398134537690207112848867575817738614385 := rfl
  have hBridge23 : ((q11EdgeS001G034082E2LogY ^ 2) * q11EdgeS001G034082E2LogH2) = N3.frac (363001156738553806972356818488904661428499045057852748150908622597748248999310696381053403585780832) (57908696312101181587056279223325158603683109050030364407202168816674780875703822873779858554466952385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57908696312101181587056279223325158603683109050030364407202168816674780875703822873779858554466952385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (173726088936303544761168837669975475811049327150091093221606506450024342627111468621339575663400857155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57908696312101181587056279223325158603683109050030364407202168816674780875703822873779858554466952385 + (363001156738553806972356818488904661428499045057852748150908622597748248999310696381053403585780832 : Int) * 3) * (173726088936303544761168837669975475811049327150091093221606506450024342627111468621339575663400857155 : Int) = (58997699782316843007973349678791872587968606185203922651654894684468025622701754962923018765224294881 : Int) * 3 * 57908696312101181587056279223325158603683109050030364407202168816674780875703822873779858554466952385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G034082E2LogY ^ 2) * q11EdgeS001G034082E2LogH2)) = N3.frac (58997699782316843007973349678791872587968606185203922651654894684468025622701754962923018765224294881) (173726088936303544761168837669975475811049327150091093221606506450024342627111468621339575663400857155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (173726088936303544761168837669975475811049327150091093221606506450024342627111468621339575663400857155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (173726088936303544761168837669975475811049327150091093221606506450024342627111468621339575663400857155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58997699782316843007973349678791872587968606185203922651654894684468025622701754962923018765224294881 : Int) * 173726088936303544761168837669975475811049327150091093221606506450024342627111468621339575663400857155 = (58997699782316843007973349678791872587968606185203922651654894684468025622701754962923018765224294881 : Int) * 173726088936303544761168837669975475811049327150091093221606506450024342627111468621339575663400857155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G034082E2LogY ^ 2) * q11EdgeS001G034082E2LogH2)) = q11EdgeS001G034082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082E2LogY ^ 2) 1 4 q11EdgeS001G034082E2LogH2 q11EdgeS001G034082E2LogH1 q11EdgeS001G034082E2LogH2_exact hBridge32
theorem q11EdgeS001G034082E2LogH0_exact : hsum (q11EdgeS001G034082E2LogY ^ 2) 0 6 = q11EdgeS001G034082E2LogH0 := by
  have hBridge1 : q11EdgeS001G034082E2LogY = N3.frac (-327650156151) (1871373099401) := rfl
  have hInt2 : (1871373099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1871373099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3502037277161705026558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-327650156151 : Int) * (-327650156151 : Int) * (3502037277161705026558801 : Int) = (107354624825774683134801 : Int) * 1871373099401 * 1871373099401 := rfl
  have hBridge6 : (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogY) = N3.frac (107354624825774683134801) (3502037277161705026558801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082E2LogY ^ 2) = (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogY) := pow_two q11EdgeS001G034082E2LogY
  have hBridge8 : (q11EdgeS001G034082E2LogY ^ 2) = N3.frac (107354624825774683134801) (3502037277161705026558801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082E2LogH0 = N3.frac (204909638465386329179888579269940514027237742039922960294463009134433906633246659496948380307259690887580851711927640435441612) (202798413156814891388750973628069422589335207853198416933508722868764180769387255127359004223758740788371515336651874469690385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082E2LogH1 = N3.frac (58997699782316843007973349678791872587968606185203922651654894684468025622701754962923018765224294881) (173726088936303544761168837669975475811049327150091093221606506450024342627111468621339575663400857155) := rfl
  have hInt19 : (3502037277161705026558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (173726088936303544761168837669975475811049327150091093221606506450024342627111468621339575663400857155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (202798413156814891388750973628069422589335207853198416933508722868764180769387255127359004223758740788371515336651874469690385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107354624825774683134801 : Int) * (58997699782316843007973349678791872587968606185203922651654894684468025622701754962923018765224294881 : Int) * (202798413156814891388750973628069422589335207853198416933508722868764180769387255127359004223758740788371515336651874469690385 : Int) = (2111225308571437791137605641871091437902534186724543360954286265669725863859404369589376083500950099209336375275765965751227 : Int) * 3502037277161705026558801 * 173726088936303544761168837669975475811049327150091093221606506450024342627111468621339575663400857155 := rfl
  have hBridge23 : ((q11EdgeS001G034082E2LogY ^ 2) * q11EdgeS001G034082E2LogH1) = N3.frac (2111225308571437791137605641871091437902534186724543360954286265669725863859404369589376083500950099209336375275765965751227) (202798413156814891388750973628069422589335207853198416933508722868764180769387255127359004223758740788371515336651874469690385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (202798413156814891388750973628069422589335207853198416933508722868764180769387255127359004223758740788371515336651874469690385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (202798413156814891388750973628069422589335207853198416933508722868764180769387255127359004223758740788371515336651874469690385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 202798413156814891388750973628069422589335207853198416933508722868764180769387255127359004223758740788371515336651874469690385 + (2111225308571437791137605641871091437902534186724543360954286265669725863859404369589376083500950099209336375275765965751227 : Int) * 1) * (202798413156814891388750973628069422589335207853198416933508722868764180769387255127359004223758740788371515336651874469690385 : Int) = (204909638465386329179888579269940514027237742039922960294463009134433906633246659496948380307259690887580851711927640435441612 : Int) * 1 * 202798413156814891388750973628069422589335207853198416933508722868764180769387255127359004223758740788371515336651874469690385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G034082E2LogY ^ 2) * q11EdgeS001G034082E2LogH1)) = N3.frac (204909638465386329179888579269940514027237742039922960294463009134433906633246659496948380307259690887580851711927640435441612) (202798413156814891388750973628069422589335207853198416933508722868764180769387255127359004223758740788371515336651874469690385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (202798413156814891388750973628069422589335207853198416933508722868764180769387255127359004223758740788371515336651874469690385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (202798413156814891388750973628069422589335207853198416933508722868764180769387255127359004223758740788371515336651874469690385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (204909638465386329179888579269940514027237742039922960294463009134433906633246659496948380307259690887580851711927640435441612 : Int) * 202798413156814891388750973628069422589335207853198416933508722868764180769387255127359004223758740788371515336651874469690385 = (204909638465386329179888579269940514027237742039922960294463009134433906633246659496948380307259690887580851711927640435441612 : Int) * 202798413156814891388750973628069422589335207853198416933508722868764180769387255127359004223758740788371515336651874469690385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G034082E2LogY ^ 2) * q11EdgeS001G034082E2LogH1)) = q11EdgeS001G034082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082E2LogY ^ 2) 0 5 q11EdgeS001G034082E2LogH1 q11EdgeS001G034082E2LogH0 q11EdgeS001G034082E2LogH1_exact hBridge32
theorem q11EdgeS001G034082E2LogP0_exact : (q11EdgeS001G034082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G034082E2LogP0 := by
  have hBridge1 : q11EdgeS001G034082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G034082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G034082E2LogP1_exact : (q11EdgeS001G034082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G034082E2LogP1 := by
  have hBridge1 : q11EdgeS001G034082E2LogP1 = N3.frac (107354624825774683134801) (3502037277161705026558801) := rfl
  have hBridge2 : q11EdgeS001G034082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G034082E2LogY = N3.frac (-327650156151) (1871373099401) := rfl
  have hInt4 : (1871373099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1871373099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3502037277161705026558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-327650156151 : Int) * (-327650156151 : Int) * (3502037277161705026558801 : Int) = (107354624825774683134801 : Int) * 1871373099401 * 1871373099401 := rfl
  have hBridge8 : (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogY) = N3.frac (107354624825774683134801) (3502037277161705026558801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082E2LogY ^ 2) = (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogY) := pow_two q11EdgeS001G034082E2LogY
  have hBridge10 : (q11EdgeS001G034082E2LogY ^ 2) = N3.frac (107354624825774683134801) (3502037277161705026558801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3502037277161705026558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3502037277161705026558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (107354624825774683134801 : Int) * (3502037277161705026558801 : Int) = (107354624825774683134801 : Int) * 1 * 3502037277161705026558801 := rfl
  have hBridge15 : (q11EdgeS001G034082E2LogP0 * (q11EdgeS001G034082E2LogY ^ 2)) = N3.frac (107354624825774683134801) (3502037277161705026558801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3502037277161705026558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3502037277161705026558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (107354624825774683134801 : Int) * 3502037277161705026558801 = (107354624825774683134801 : Int) * 3502037277161705026558801 := rfl
  have hBridge19 : (q11EdgeS001G034082E2LogP0 * (q11EdgeS001G034082E2LogY ^ 2)) = q11EdgeS001G034082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082E2LogY ^ 2) 0 q11EdgeS001G034082E2LogP0 q11EdgeS001G034082E2LogP1 q11EdgeS001G034082E2LogP0_exact hBridge19
theorem q11EdgeS001G034082E2LogP2_exact : (q11EdgeS001G034082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G034082E2LogP2 := by
  have hBridge1 : q11EdgeS001G034082E2LogP2 = N3.frac (11525015471482837915215232646028995104337309601) (12264265090630168790800540784464136536779910557601) := rfl
  have hBridge2 : q11EdgeS001G034082E2LogP1 = N3.frac (107354624825774683134801) (3502037277161705026558801) := rfl
  have hBridge3 : q11EdgeS001G034082E2LogY = N3.frac (-327650156151) (1871373099401) := rfl
  have hInt4 : (1871373099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1871373099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3502037277161705026558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-327650156151 : Int) * (-327650156151 : Int) * (3502037277161705026558801 : Int) = (107354624825774683134801 : Int) * 1871373099401 * 1871373099401 := rfl
  have hBridge8 : (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogY) = N3.frac (107354624825774683134801) (3502037277161705026558801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082E2LogY ^ 2) = (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogY) := pow_two q11EdgeS001G034082E2LogY
  have hBridge10 : (q11EdgeS001G034082E2LogY ^ 2) = N3.frac (107354624825774683134801) (3502037277161705026558801) := hBridge9.trans hBridge8
  have hInt11 : (3502037277161705026558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3502037277161705026558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12264265090630168790800540784464136536779910557601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (107354624825774683134801 : Int) * (107354624825774683134801 : Int) * (12264265090630168790800540784464136536779910557601 : Int) = (11525015471482837915215232646028995104337309601 : Int) * 3502037277161705026558801 * 3502037277161705026558801 := rfl
  have hBridge15 : (q11EdgeS001G034082E2LogP1 * (q11EdgeS001G034082E2LogY ^ 2)) = N3.frac (11525015471482837915215232646028995104337309601) (12264265090630168790800540784464136536779910557601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12264265090630168790800540784464136536779910557601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12264265090630168790800540784464136536779910557601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11525015471482837915215232646028995104337309601 : Int) * 12264265090630168790800540784464136536779910557601 = (11525015471482837915215232646028995104337309601 : Int) * 12264265090630168790800540784464136536779910557601 := rfl
  have hBridge19 : (q11EdgeS001G034082E2LogP1 * (q11EdgeS001G034082E2LogY ^ 2)) = q11EdgeS001G034082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082E2LogY ^ 2) 1 q11EdgeS001G034082E2LogP1 q11EdgeS001G034082E2LogP2 q11EdgeS001G034082E2LogP1_exact hBridge19
theorem q11EdgeS001G034082E2LogP3_exact : (q11EdgeS001G034082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G034082E2LogP3 := by
  have hBridge1 : q11EdgeS001G034082E2LogP3 = N3.frac (1237263712052288785928294809735565511378745858396993353898405154524401) (42949913524379827838390035896562247580254894903091447046360695002123996401) := rfl
  have hBridge2 : q11EdgeS001G034082E2LogP2 = N3.frac (11525015471482837915215232646028995104337309601) (12264265090630168790800540784464136536779910557601) := rfl
  have hBridge3 : q11EdgeS001G034082E2LogY = N3.frac (-327650156151) (1871373099401) := rfl
  have hInt4 : (1871373099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1871373099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3502037277161705026558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-327650156151 : Int) * (-327650156151 : Int) * (3502037277161705026558801 : Int) = (107354624825774683134801 : Int) * 1871373099401 * 1871373099401 := rfl
  have hBridge8 : (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogY) = N3.frac (107354624825774683134801) (3502037277161705026558801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082E2LogY ^ 2) = (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogY) := pow_two q11EdgeS001G034082E2LogY
  have hBridge10 : (q11EdgeS001G034082E2LogY ^ 2) = N3.frac (107354624825774683134801) (3502037277161705026558801) := hBridge9.trans hBridge8
  have hInt11 : (12264265090630168790800540784464136536779910557601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3502037277161705026558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42949913524379827838390035896562247580254894903091447046360695002123996401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11525015471482837915215232646028995104337309601 : Int) * (107354624825774683134801 : Int) * (42949913524379827838390035896562247580254894903091447046360695002123996401 : Int) = (1237263712052288785928294809735565511378745858396993353898405154524401 : Int) * 12264265090630168790800540784464136536779910557601 * 3502037277161705026558801 := rfl
  have hBridge15 : (q11EdgeS001G034082E2LogP2 * (q11EdgeS001G034082E2LogY ^ 2)) = N3.frac (1237263712052288785928294809735565511378745858396993353898405154524401) (42949913524379827838390035896562247580254894903091447046360695002123996401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42949913524379827838390035896562247580254894903091447046360695002123996401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42949913524379827838390035896562247580254894903091447046360695002123996401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1237263712052288785928294809735565511378745858396993353898405154524401 : Int) * 42949913524379827838390035896562247580254894903091447046360695002123996401 = (1237263712052288785928294809735565511378745858396993353898405154524401 : Int) * 42949913524379827838390035896562247580254894903091447046360695002123996401 := rfl
  have hBridge19 : (q11EdgeS001G034082E2LogP2 * (q11EdgeS001G034082E2LogY ^ 2)) = q11EdgeS001G034082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082E2LogY ^ 2) 2 q11EdgeS001G034082E2LogP2 q11EdgeS001G034082E2LogP3 q11EdgeS001G034082E2LogP2_exact hBridge19
theorem q11EdgeS001G034082E2LogP4_exact : (q11EdgeS001G034082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G034082E2LogP4 := by
  have hBridge1 : q11EdgeS001G034082E2LogP4 = N3.frac (132825981617918780726915017533066262773284975851447184892968614989964399962036164774926779201) (150412198213249822304042283696948463905670413116961985473252386536817612664165773698129502738875201) := rfl
  have hBridge2 : q11EdgeS001G034082E2LogP3 = N3.frac (1237263712052288785928294809735565511378745858396993353898405154524401) (42949913524379827838390035896562247580254894903091447046360695002123996401) := rfl
  have hBridge3 : q11EdgeS001G034082E2LogY = N3.frac (-327650156151) (1871373099401) := rfl
  have hInt4 : (1871373099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1871373099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3502037277161705026558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-327650156151 : Int) * (-327650156151 : Int) * (3502037277161705026558801 : Int) = (107354624825774683134801 : Int) * 1871373099401 * 1871373099401 := rfl
  have hBridge8 : (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogY) = N3.frac (107354624825774683134801) (3502037277161705026558801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082E2LogY ^ 2) = (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogY) := pow_two q11EdgeS001G034082E2LogY
  have hBridge10 : (q11EdgeS001G034082E2LogY ^ 2) = N3.frac (107354624825774683134801) (3502037277161705026558801) := hBridge9.trans hBridge8
  have hInt11 : (42949913524379827838390035896562247580254894903091447046360695002123996401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3502037277161705026558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (150412198213249822304042283696948463905670413116961985473252386536817612664165773698129502738875201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1237263712052288785928294809735565511378745858396993353898405154524401 : Int) * (107354624825774683134801 : Int) * (150412198213249822304042283696948463905670413116961985473252386536817612664165773698129502738875201 : Int) = (132825981617918780726915017533066262773284975851447184892968614989964399962036164774926779201 : Int) * 42949913524379827838390035896562247580254894903091447046360695002123996401 * 3502037277161705026558801 := rfl
  have hBridge15 : (q11EdgeS001G034082E2LogP3 * (q11EdgeS001G034082E2LogY ^ 2)) = N3.frac (132825981617918780726915017533066262773284975851447184892968614989964399962036164774926779201) (150412198213249822304042283696948463905670413116961985473252386536817612664165773698129502738875201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (150412198213249822304042283696948463905670413116961985473252386536817612664165773698129502738875201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (150412198213249822304042283696948463905670413116961985473252386536817612664165773698129502738875201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132825981617918780726915017533066262773284975851447184892968614989964399962036164774926779201 : Int) * 150412198213249822304042283696948463905670413116961985473252386536817612664165773698129502738875201 = (132825981617918780726915017533066262773284975851447184892968614989964399962036164774926779201 : Int) * 150412198213249822304042283696948463905670413116961985473252386536817612664165773698129502738875201 := rfl
  have hBridge19 : (q11EdgeS001G034082E2LogP3 * (q11EdgeS001G034082E2LogY ^ 2)) = q11EdgeS001G034082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082E2LogY ^ 2) 3 q11EdgeS001G034082E2LogP3 q11EdgeS001G034082E2LogP4 q11EdgeS001G034082E2LogP3_exact hBridge19
theorem q11EdgeS001G034082E2LogP5_exact : (q11EdgeS001G034082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G034082E2LogP5 := by
  have hBridge1 : q11EdgeS001G034082E2LogP5 = N3.frac (14259483423706915250082191809807563939187312265460159480536168132032870874353969573012126089487739914741673046074001) (526749125082636081529223308124855643089182358060255628398723955503283586413992870460672738243529196852913026848446427194001) := rfl
  have hBridge2 : q11EdgeS001G034082E2LogP4 = N3.frac (132825981617918780726915017533066262773284975851447184892968614989964399962036164774926779201) (150412198213249822304042283696948463905670413116961985473252386536817612664165773698129502738875201) := rfl
  have hBridge3 : q11EdgeS001G034082E2LogY = N3.frac (-327650156151) (1871373099401) := rfl
  have hInt4 : (1871373099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1871373099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3502037277161705026558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-327650156151 : Int) * (-327650156151 : Int) * (3502037277161705026558801 : Int) = (107354624825774683134801 : Int) * 1871373099401 * 1871373099401 := rfl
  have hBridge8 : (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogY) = N3.frac (107354624825774683134801) (3502037277161705026558801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082E2LogY ^ 2) = (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogY) := pow_two q11EdgeS001G034082E2LogY
  have hBridge10 : (q11EdgeS001G034082E2LogY ^ 2) = N3.frac (107354624825774683134801) (3502037277161705026558801) := hBridge9.trans hBridge8
  have hInt11 : (150412198213249822304042283696948463905670413116961985473252386536817612664165773698129502738875201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3502037277161705026558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (526749125082636081529223308124855643089182358060255628398723955503283586413992870460672738243529196852913026848446427194001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132825981617918780726915017533066262773284975851447184892968614989964399962036164774926779201 : Int) * (107354624825774683134801 : Int) * (526749125082636081529223308124855643089182358060255628398723955503283586413992870460672738243529196852913026848446427194001 : Int) = (14259483423706915250082191809807563939187312265460159480536168132032870874353969573012126089487739914741673046074001 : Int) * 150412198213249822304042283696948463905670413116961985473252386536817612664165773698129502738875201 * 3502037277161705026558801 := rfl
  have hBridge15 : (q11EdgeS001G034082E2LogP4 * (q11EdgeS001G034082E2LogY ^ 2)) = N3.frac (14259483423706915250082191809807563939187312265460159480536168132032870874353969573012126089487739914741673046074001) (526749125082636081529223308124855643089182358060255628398723955503283586413992870460672738243529196852913026848446427194001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (526749125082636081529223308124855643089182358060255628398723955503283586413992870460672738243529196852913026848446427194001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (526749125082636081529223308124855643089182358060255628398723955503283586413992870460672738243529196852913026848446427194001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14259483423706915250082191809807563939187312265460159480536168132032870874353969573012126089487739914741673046074001 : Int) * 526749125082636081529223308124855643089182358060255628398723955503283586413992870460672738243529196852913026848446427194001 = (14259483423706915250082191809807563939187312265460159480536168132032870874353969573012126089487739914741673046074001 : Int) * 526749125082636081529223308124855643089182358060255628398723955503283586413992870460672738243529196852913026848446427194001 := rfl
  have hBridge19 : (q11EdgeS001G034082E2LogP4 * (q11EdgeS001G034082E2LogY ^ 2)) = q11EdgeS001G034082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082E2LogY ^ 2) 4 q11EdgeS001G034082E2LogP4 q11EdgeS001G034082E2LogP5 q11EdgeS001G034082E2LogP4_exact hBridge19
theorem q11EdgeS001G034082E2LogP6_exact : (q11EdgeS001G034082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G034082E2LogP6 := by
  have hBridge1 : q11EdgeS001G034082E2LogP6 = N3.frac (1530821493161408978749964921381374087362779714867567098211759573080665075756723738633902424457069900271260036463497968289118838600504408801) (1844695071751705244201864047468024732136871360193237034544144248228679316520370447251146427079886098538227975974242995483729392660228750711460952801) := rfl
  have hBridge2 : q11EdgeS001G034082E2LogP5 = N3.frac (14259483423706915250082191809807563939187312265460159480536168132032870874353969573012126089487739914741673046074001) (526749125082636081529223308124855643089182358060255628398723955503283586413992870460672738243529196852913026848446427194001) := rfl
  have hBridge3 : q11EdgeS001G034082E2LogY = N3.frac (-327650156151) (1871373099401) := rfl
  have hInt4 : (1871373099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1871373099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3502037277161705026558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-327650156151 : Int) * (-327650156151 : Int) * (3502037277161705026558801 : Int) = (107354624825774683134801 : Int) * 1871373099401 * 1871373099401 := rfl
  have hBridge8 : (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogY) = N3.frac (107354624825774683134801) (3502037277161705026558801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082E2LogY ^ 2) = (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogY) := pow_two q11EdgeS001G034082E2LogY
  have hBridge10 : (q11EdgeS001G034082E2LogY ^ 2) = N3.frac (107354624825774683134801) (3502037277161705026558801) := hBridge9.trans hBridge8
  have hInt11 : (526749125082636081529223308124855643089182358060255628398723955503283586413992870460672738243529196852913026848446427194001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3502037277161705026558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1844695071751705244201864047468024732136871360193237034544144248228679316520370447251146427079886098538227975974242995483729392660228750711460952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14259483423706915250082191809807563939187312265460159480536168132032870874353969573012126089487739914741673046074001 : Int) * (107354624825774683134801 : Int) * (1844695071751705244201864047468024732136871360193237034544144248228679316520370447251146427079886098538227975974242995483729392660228750711460952801 : Int) = (1530821493161408978749964921381374087362779714867567098211759573080665075756723738633902424457069900271260036463497968289118838600504408801 : Int) * 526749125082636081529223308124855643089182358060255628398723955503283586413992870460672738243529196852913026848446427194001 * 3502037277161705026558801 := rfl
  have hBridge15 : (q11EdgeS001G034082E2LogP5 * (q11EdgeS001G034082E2LogY ^ 2)) = N3.frac (1530821493161408978749964921381374087362779714867567098211759573080665075756723738633902424457069900271260036463497968289118838600504408801) (1844695071751705244201864047468024732136871360193237034544144248228679316520370447251146427079886098538227975974242995483729392660228750711460952801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1844695071751705244201864047468024732136871360193237034544144248228679316520370447251146427079886098538227975974242995483729392660228750711460952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1844695071751705244201864047468024732136871360193237034544144248228679316520370447251146427079886098538227975974242995483729392660228750711460952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1530821493161408978749964921381374087362779714867567098211759573080665075756723738633902424457069900271260036463497968289118838600504408801 : Int) * 1844695071751705244201864047468024732136871360193237034544144248228679316520370447251146427079886098538227975974242995483729392660228750711460952801 = (1530821493161408978749964921381374087362779714867567098211759573080665075756723738633902424457069900271260036463497968289118838600504408801 : Int) * 1844695071751705244201864047468024732136871360193237034544144248228679316520370447251146427079886098538227975974242995483729392660228750711460952801 := rfl
  have hBridge19 : (q11EdgeS001G034082E2LogP5 * (q11EdgeS001G034082E2LogY ^ 2)) = q11EdgeS001G034082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082E2LogY ^ 2) 5 q11EdgeS001G034082E2LogP5 q11EdgeS001G034082E2LogP6 q11EdgeS001G034082E2LogP5_exact hBridge19
def q11EdgeS001G034082E2LogPositive : QI := ⟨((-956635948749 : Rat) / 549755813888), ((-478317974209 : Rat) / 274877906944)⟩
theorem q11EdgeS001G034082E2LogPositive_exact : logPos q11EdgeS001G034082E2LogArgument q11EdgeS001G034082E2LogK = q11EdgeS001G034082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G034082E2LogArgument q11EdgeS001G034082E2LogK q11EdgeS001G034082E2LogDown q11EdgeS001G034082E2LogUp q11EdgeS001G034082E2LogY q11EdgeS001G034082E2LogH0 q11EdgeS001G034082E2LogP6 q11EdgeS001G034082E2LogPositive
    q11EdgeS001G034082E2LogDown_exact q11EdgeS001G034082E2LogUp_exact q11EdgeS001G034082E2LogY_exact q11EdgeS001G034082E2LogH0_exact q11EdgeS001G034082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082E2LogDown = N3.frac (771861471625) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G034082E2LogUp = N3.frac (385930735813) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G034082E2LogY = N3.frac (-327650156151) (1871373099401) := rfl
  have hBridge7 : q11EdgeS001G034082E2LogH0 = N3.frac (204909638465386329179888579269940514027237742039922960294463009134433906633246659496948380307259690887580851711927640435441612) (202798413156814891388750973628069422589335207853198416933508722868764180769387255127359004223758740788371515336651874469690385) := rfl
  have hBridge8 : q11EdgeS001G034082E2LogP6 = N3.frac (1530821493161408978749964921381374087362779714867567098211759573080665075756723738633902424457069900271260036463497968289118838600504408801) (1844695071751705244201864047468024732136871360193237034544144248228679316520370447251146427079886098538227975974242995483729392660228750711460952801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (771861471625 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 771861471624 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G034082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1871373099401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1871373099400 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-327650156151 : Int) * 1 < (0 : Int) * 1871373099401 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 327650156150 rfl
  have hBridge16 : q11EdgeS001G034082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G034082E2LogY) = N3.frac (327650156151) (1871373099401) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-327650156151) (1871373099401))
  have hInt18 : (1871373099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (202798413156814891388750973628069422589335207853198416933508722868764180769387255127359004223758740788371515336651874469690385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (379511494982873219943398094704516689163000670728372476907886860848788393136978868447313748725840444871199760875013224260500879010298959385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-327650156151 : Int) * (204909638465386329179888579269940514027237742039922960294463009134433906633246659496948380307259690887580851711927640435441612 : Int) * (379511494982873219943398094704516689163000670728372476907886860848788393136978868447313748725840444871199760875013224260500879010298959385 : Int) = (-67138675040028786764331180766577551001505652046581415216490977883590608859372222672274263915660171078223857850050667057885425806443155412 : Int) * 1871373099401 * 202798413156814891388750973628069422589335207853198416933508722868764180769387255127359004223758740788371515336651874469690385 := rfl
  have hBridge22 : (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogH0) = N3.frac (-67138675040028786764331180766577551001505652046581415216490977883590608859372222672274263915660171078223857850050667057885425806443155412) (379511494982873219943398094704516689163000670728372476907886860848788393136978868447313748725840444871199760875013224260500879010298959385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (379511494982873219943398094704516689163000670728372476907886860848788393136978868447313748725840444871199760875013224260500879010298959385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (379511494982873219943398094704516689163000670728372476907886860848788393136978868447313748725840444871199760875013224260500879010298959385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-67138675040028786764331180766577551001505652046581415216490977883590608859372222672274263915660171078223857850050667057885425806443155412 : Int) * (379511494982873219943398094704516689163000670728372476907886860848788393136978868447313748725840444871199760875013224260500879010298959385 : Int) = (-134277350080057573528662361533155102003011304093162830432981955767181217718744445344548527831320342156447715700101334115770851612886310824 : Int) * 1 * 379511494982873219943398094704516689163000670728372476907886860848788393136978868447313748725840444871199760875013224260500879010298959385 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogH0)) = N3.frac (-134277350080057573528662361533155102003011304093162830432981955767181217718744445344548527831320342156447715700101334115770851612886310824) (379511494982873219943398094704516689163000670728372476907886860848788393136978868447313748725840444871199760875013224260500879010298959385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1871373099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1844695071751705244201864047468024732136871360193237034544144248228679316520370447251146427079886098538227975974242995483729392660228750711460952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3452112733873738725149027907011868029422299767076048643613933324962930716773627946425062469894973686047537382881246077003101118808935617724556867095995942372201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (327650156151 : Int) * (1530821493161408978749964921381374087362779714867567098211759573080665075756723738633902424457069900271260036463497968289118838600504408801 : Int) * (3452112733873738725149027907011868029422299767076048643613933324962930716773627946425062469894973686047537382881246077003101118808935617724556867095995942372201 : Int) = (501573901273642630534599447276379658347359889361773616014552976984349008190622777451566640795856434219800348204791063121601033781651035851011588684951 : Int) * 1871373099401 * 1844695071751705244201864047468024732136871360193237034544144248228679316520370447251146427079886098538227975974242995483729392660228750711460952801 := rfl
  have hBridge32 : ((-q11EdgeS001G034082E2LogY) * q11EdgeS001G034082E2LogP6) = N3.frac (501573901273642630534599447276379658347359889361773616014552976984349008190622777451566640795856434219800348204791063121601033781651035851011588684951) (3452112733873738725149027907011868029422299767076048643613933324962930716773627946425062469894973686047537382881246077003101118808935617724556867095995942372201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1871373099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1871373099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3502037277161705026558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-327650156151 : Int) * (-327650156151 : Int) * (3502037277161705026558801 : Int) = (107354624825774683134801 : Int) * 1871373099401 * 1871373099401 := rfl
  have hBridge37 : (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogY) = N3.frac (107354624825774683134801) (3502037277161705026558801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G034082E2LogY ^ 2) = (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogY) := pow_two q11EdgeS001G034082E2LogY
  have hBridge39 : (q11EdgeS001G034082E2LogY ^ 2) = N3.frac (107354624825774683134801) (3502037277161705026558801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3502037277161705026558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3502037277161705026558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3502037277161705026558801 - (107354624825774683134801 : Int) * 1) * (3502037277161705026558801 : Int) = (3394682652335930343424000 : Int) * 1 * 3502037277161705026558801 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G034082E2LogY ^ 2)) = N3.frac (3394682652335930343424000) (3502037277161705026558801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3452112733873738725149027907011868029422299767076048643613933324962930716773627946425062469894973686047537382881246077003101118808935617724556867095995942372201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3502037277161705026558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3346288541247880996623860228044452671537013881507627340222334126987989340727607297271419726628661526192136690227446253987942166164634793459988809556137345024000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3394682652335930343424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (501573901273642630534599447276379658347359889361773616014552976984349008190622777451566640795856434219800348204791063121601033781651035851011588684951 : Int) * 3502037277161705026558801 * (3346288541247880996623860228044452671537013881507627340222334126987989340727607297271419726628661526192136690227446253987942166164634793459988809556137345024000 : Int) = (501573901273642630534599447276379658347359889361773616014552976984349008190622777451566640795856434219800348204791063121601033781651035851011588684951 : Int) * 3452112733873738725149027907011868029422299767076048643613933324962930716773627946425062469894973686047537382881246077003101118808935617724556867095995942372201 * (3394682652335930343424000 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G034082E2LogY) * q11EdgeS001G034082E2LogP6) / ((1 : Rat) - (q11EdgeS001G034082E2LogY ^ 2))) = N3.frac (501573901273642630534599447276379658347359889361773616014552976984349008190622777451566640795856434219800348204791063121601033781651035851011588684951) (3346288541247880996623860228044452671537013881507627340222334126987989340727607297271419726628661526192136690227446253987942166164634793459988809556137345024000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3346288541247880996623860228044452671537013881507627340222334126987989340727607297271419726628661526192136690227446253987942166164634793459988809556137345024000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1673144270623940498311930114022226335768506940753813670111167063493994670363803648635709863314330763096068345113723126993971083082317396729994404778068672512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (501573901273642630534599447276379658347359889361773616014552976984349008190622777451566640795856434219800348204791063121601033781651035851011588684951 : Int) * (1673144270623940498311930114022226335768506940753813670111167063493994670363803648635709863314330763096068345113723126993971083082317396729994404778068672512000 : Int) = (501573901273642630534599447276379658347359889361773616014552976984349008190622777451566640795856434219800348204791063121601033781651035851011588684951 : Int) * 1 * 3346288541247880996623860228044452671537013881507627340222334126987989340727607297271419726628661526192136690227446253987942166164634793459988809556137345024000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G034082E2LogY) * q11EdgeS001G034082E2LogP6) / ((1 : Rat) - (q11EdgeS001G034082E2LogY ^ 2)))) = N3.frac (501573901273642630534599447276379658347359889361773616014552976984349008190622777451566640795856434219800348204791063121601033781651035851011588684951) (1673144270623940498311930114022226335768506940753813670111167063493994670363803648635709863314330763096068345113723126993971083082317396729994404778068672512000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G034082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G034082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G034082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G034082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((385930735813 : Int) * 1099511627776 - (771861471625 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G034082E2LogUp - q11EdgeS001G034082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (771861471625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (771861471625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (771861471625 : Int) = (1 : Int) * 1099511627776 * (771861471625 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G034082E2LogUp - q11EdgeS001G034082E2LogDown) / q11EdgeS001G034082E2LogDown) = N3.frac (1) (771861471625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (379511494982873219943398094704516689163000670728372476907886860848788393136978868447313748725840444871199760875013224260500879010298959385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1673144270623940498311930114022226335768506940753813670111167063493994670363803648635709863314330763096068345113723126993971083082317396729994404778068672512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (128832108838043418370018618779711427854175034438043652598559863889037589618012880944949659475203468758397262573756680778535773397338439548209569167911287783424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-134277350080057573528662361533155102003011304093162830432981955767181217718744445344548527831320342156447715700101334115770851612886310824 : Int) * 1673144270623940498311930114022226335768506940753813670111167063493994670363803648635709863314330763096068345113723126993971083082317396729994404778068672512000 - (501573901273642630534599447276379658347359889361773616014552976984349008190622777451566640795856434219800348204791063121601033781651035851011588684951 : Int) * 379511494982873219943398094704516689163000670728372476907886860848788393136978868447313748725840444871199760875013224260500879010298959385) * (128832108838043418370018618779711427854175034438043652598559863889037589618012880944949659475203468758397262573756680778535773397338439548209569167911287783424000 : Int) = (-45582899130462199632612778354277100061490090327055290475679746472079073002526988399598092420551524614661584926538096755358754594227564457118976555225365170878827 : Int) * 379511494982873219943398094704516689163000670728372476907886860848788393136978868447313748725840444871199760875013224260500879010298959385 * 1673144270623940498311930114022226335768506940753813670111167063493994670363803648635709863314330763096068345113723126993971083082317396729994404778068672512000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082E2LogY) * q11EdgeS001G034082E2LogP6) / ((1 : Rat) - (q11EdgeS001G034082E2LogY ^ 2))))) = N3.frac (-45582899130462199632612778354277100061490090327055290475679746472079073002526988399598092420551524614661584926538096755358754594227564457118976555225365170878827) (128832108838043418370018618779711427854175034438043652598559863889037589618012880944949659475203468758397262573756680778535773397338439548209569167911287783424000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G034082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (128832108838043418370018618779711427854175034438043652598559863889037589618012880944949659475203468758397262573756680778535773397338439548209569167911287783424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (491455493309186624031137919539304458061885965110945330042113738590383871528674625186728132153333544763173151297594760049956410970071561997259403869290496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-45582899130462199632612778354277100061490090327055290475679746472079073002526988399598092420551524614661584926538096755358754594227564457118976555225365170878827 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 128832108838043418370018618779711427854175034438043652598559863889037589618012880944949659475203468758397262573756680778535773397338439548209569167911287783424000) * (491455493309186624031137919539304458061885965110945330042113738590383871528674625186728132153333544763173151297594760049956410970071561997259403869290496000000000000000000000 : Int) = (-855186939788153892695134473272011323308307056894051446494846143774423808178173200739729041782400206777255997836423379082550268720854247092865225111792248064596318656800804531 : Int) * 128832108838043418370018618779711427854175034438043652598559863889037589618012880944949659475203468758397262573756680778535773397338439548209569167911287783424000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082E2LogY) * q11EdgeS001G034082E2LogP6) / ((1 : Rat) - (q11EdgeS001G034082E2LogY ^ 2))))) + ((q11EdgeS001G034082E2LogK : Rat) * L2.hi)) = N3.frac (-855186939788153892695134473272011323308307056894051446494846143774423808178173200739729041782400206777255997836423379082550268720854247092865225111792248064596318656800804531) (491455493309186624031137919539304458061885965110945330042113738590383871528674625186728132153333544763173151297594760049956410970071561997259403869290496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (379511494982873219943398094704516689163000670728372476907886860848788393136978868447313748725840444871199760875013224260500879010298959385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1673144270623940498311930114022226335768506940753813670111167063493994670363803648635709863314330763096068345113723126993971083082317396729994404778068672512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (128832108838043418370018618779711427854175034438043652598559863889037589618012880944949659475203468758397262573756680778535773397338439548209569167911287783424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-134277350080057573528662361533155102003011304093162830432981955767181217718744445344548527831320342156447715700101334115770851612886310824 : Int) * 1673144270623940498311930114022226335768506940753813670111167063493994670363803648635709863314330763096068345113723126993971083082317396729994404778068672512000 + (501573901273642630534599447276379658347359889361773616014552976984349008190622777451566640795856434219800348204791063121601033781651035851011588684951 : Int) * 379511494982873219943398094704516689163000670728372476907886860848788393136978868447313748725840444871199760875013224260500879010298959385) * (128832108838043418370018618779711427854175034438043652598559863889037589618012880944949659475203468758397262573756680778535773397338439548209569167911287783424000 : Int) = (-45582899053219818836471813251948785180927622941561867513966609605837914546937241138242184693010261932099694056688843131820930873501005254744717034169580513396373 : Int) * 379511494982873219943398094704516689163000670728372476907886860848788393136978868447313748725840444871199760875013224260500879010298959385 * 1673144270623940498311930114022226335768506940753813670111167063493994670363803648635709863314330763096068345113723126993971083082317396729994404778068672512000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082E2LogY) * q11EdgeS001G034082E2LogP6) / ((1 : Rat) - (q11EdgeS001G034082E2LogY ^ 2))))) = N3.frac (-45582899053219818836471813251948785180927622941561867513966609605837914546937241138242184693010261932099694056688843131820930873501005254744717034169580513396373) (128832108838043418370018618779711427854175034438043652598559863889037589618012880944949659475203468758397262573756680778535773397338439548209569167911287783424000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (128832108838043418370018618779711427854175034438043652598559863889037589618012880944949659475203468758397262573756680778535773397338439548209569167911287783424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (771861471625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (128832108838043418370018618779711427854175034438043652598559863889037589618012880944949659475203468758397262573756680778535773397338439548209569167911287783424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-45582899053219818836471813251948785180927622941561867513966609605837914546937241138242184693010261932099694056688843131820930873501005254744717034169580513396373 : Int) * 771861471625 + (1 : Int) * 128832108838043418370018618779711427854175034438043652598559863889037589618012880944949659475203468758397262573756680778535773397338439548209569167911287783424000) * (128832108838043418370018618779711427854175034438043652598559863889037589618012880944949659475203468758397262573756680778535773397338439548209569167911287783424000 : Int) = (-45582899053052907915828484375428223538650286881305479879380556558785023485503523485788018667976093729877240667291247595924231774184129472608039977888860408645269 : Int) * 128832108838043418370018618779711427854175034438043652598559863889037589618012880944949659475203468758397262573756680778535773397338439548209569167911287783424000 * 771861471625 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082E2LogY) * q11EdgeS001G034082E2LogP6) / ((1 : Rat) - (q11EdgeS001G034082E2LogY ^ 2))))) + ((q11EdgeS001G034082E2LogUp - q11EdgeS001G034082E2LogDown) / q11EdgeS001G034082E2LogDown)) = N3.frac (-45582899053052907915828484375428223538650286881305479879380556558785023485503523485788018667976093729877240667291247595924231774184129472608039977888860408645269) (128832108838043418370018618779711427854175034438043652598559863889037589618012880944949659475203468758397262573756680778535773397338439548209569167911287783424000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G034082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (128832108838043418370018618779711427854175034438043652598559863889037589618012880944949659475203468758397262573756680778535773397338439548209569167911287783424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (491455493309186624031137919539304458061885965110945330042113738590383871528674625186728132153333544763173151297594760049956410970071561997259403869290496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-45582899053052907915828484375428223538650286881305479879380556558785023485503523485788018667976093729877240667291247595924231774184129472608039977888860408645269 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 128832108838043418370018618779711427854175034438043652598559863889037589618012880944949659475203468758397262573756680778535773397338439548209569167911287783424000) * (491455493309186624031137919539304458061885965110945330042113738590383871528674625186728132153333544763173151297594760049956410970071561997259403869290496000000000000000000000 : Int) = (-855186939492860879248166554126331989203464524990558582069158201337556525988916209766873859394813778529139529108559090382632218545412702193618978300378743878614655378847379789 : Int) * 128832108838043418370018618779711427854175034438043652598559863889037589618012880944949659475203468758397262573756680778535773397338439548209569167911287783424000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082E2LogY) * q11EdgeS001G034082E2LogP6) / ((1 : Rat) - (q11EdgeS001G034082E2LogY ^ 2))))) + ((q11EdgeS001G034082E2LogUp - q11EdgeS001G034082E2LogDown) / q11EdgeS001G034082E2LogDown)) + ((q11EdgeS001G034082E2LogK : Rat) * L2.lo)) = N3.frac (-855186939492860879248166554126331989203464524990558582069158201337556525988916209766873859394813778529139529108559090382632218545412702193618978300378743878614655378847379789) (491455493309186624031137919539304458061885965110945330042113738590383871528674625186728132153333544763173151297594760049956410970071561997259403869290496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (491455493309186624031137919539304458061885965110945330042113738590383871528674625186728132153333544763173151297594760049956410970071561997259403869290496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1913271897498 : Int) * 491455493309186624031137919539304458061885965110945330042113738590383871528674625186728132153333544763173151297594760049956410970071561997259403869290496000000000000000000000 ≤ (-855186939788153892695134473272011323308307056894051446494846143774423808178173200739729041782400206777255997836423379082550268720854247092865225111792248064596318656800804531 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233948195837832730583555554974622351907048991181163747465247769410761068655789927918208133191086978892363727284952250286049733026086818270384210654895085323749517533793746944 rfl
  have hInt115 : (-855186939788153892695134473272011323308307056894051446494846143774423808178173200739729041782400206777255997836423379082550268720854247092865225111792248064596318656800804531 : Int) * 1099511627776 < ((-1913271897498 : Int)+1) * 491455493309186624031137919539304458061885965110945330042113738590383871528674625186728132153333544763173151297594760049956410970071561997259403869290496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 257507297471353893447582364564682106154836973929781582576865969179622802872884697268519998962246565870809424012642509763906677943984743726875193214395410676250482466206253055 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082E2LogY) * q11EdgeS001G034082E2LogP6) / ((1 : Rat) - (q11EdgeS001G034082E2LogY ^ 2))))) + ((q11EdgeS001G034082E2LogK : Rat) * L2.hi))) = N3.frac (-1913271897498) 1099511627776 := root129_rdn_cert (-1913271897498 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (491455493309186624031137919539304458061885965110945330042113738590383871528674625186728132153333544763173151297594760049956410970071561997259403869290496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1913271896836 : Int)-1) * 491455493309186624031137919539304458061885965110945330042113738590383871528674625186728132153333544763173151297594760049956410970071561997259403869290496000000000000000000000 < (-855186939492860879248166554126331989203464524990558582069158201337556525988916209766873859394813778529139529108559090382632218545412702193618978300378743878614655378847379789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59969004421427677518830658433539670367077157535333567004200115154109032753602096783432638809980427441974756042114003468637493515215085157829936010765660554243489524126580735 rfl
  have hInt119 : (-855186939492860879248166554126331989203464524990558582069158201337556525988916209766873859394813778529139529108559090382632218545412702193618978300378743878614655378847379789 : Int) * 1099511627776 ≤ (-1913271896836 : Int) * 491455493309186624031137919539304458061885965110945330042113738590383871528674625186728132153333544763173151297594760049956410970071561997259403869290496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 431486488887758946512307261105764787694808807575611763037913623436274838775072528403295493343353117321198395255480756581318917454856476839429467858524835445756510475873419264 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082E2LogY) * q11EdgeS001G034082E2LogP6) / ((1 : Rat) - (q11EdgeS001G034082E2LogY ^ 2))))) + ((q11EdgeS001G034082E2LogUp - q11EdgeS001G034082E2LogDown) / q11EdgeS001G034082E2LogDown)) + ((q11EdgeS001G034082E2LogK : Rat) * L2.lo))) = N3.frac (-1913271896836) 1099511627776 := root129_rup_cert (-1913271896836 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G034082E2LogPositive.lo = N3.frac (-956635948749) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G034082E2LogPositive.hi = N3.frac (-478317974209) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1913271897498 : Int) * 549755813888 = (-956635948749 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082E2LogY) * q11EdgeS001G034082E2LogP6) / ((1 : Rat) - (q11EdgeS001G034082E2LogY ^ 2))))) + ((q11EdgeS001G034082E2LogK : Rat) * L2.hi))) = q11EdgeS001G034082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1913271896836 : Int) * 274877906944 = (-478317974209 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G034082E2LogY * q11EdgeS001G034082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082E2LogY) * q11EdgeS001G034082E2LogP6) / ((1 : Rat) - (q11EdgeS001G034082E2LogY ^ 2))))) + ((q11EdgeS001G034082E2LogUp - q11EdgeS001G034082E2LogDown) / q11EdgeS001G034082E2LogDown)) + ((q11EdgeS001G034082E2LogK : Rat) * L2.lo))) = q11EdgeS001G034082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G034082E2LogValue : QI := ⟨((-956635948749 : Rat) / 549755813888), ((-478317974209 : Rat) / 274877906944)⟩
theorem q11EdgeS001G034082E2LogValue_exact : logI q11EdgeS001G034082E2LogArgument = q11EdgeS001G034082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G034082E2LogArgument q11EdgeS001G034082E2LogK q11EdgeS001G034082E2LogPositive q11EdgeS001G034082E2LogValue q11EdgeS001G034082E2LogK_exact q11EdgeS001G034082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082E2LogArgument = N3.frac (7066056151665593435236785447776278073041) (40262203449071947362832730078226025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40262203449071947362832730078226025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40262203449071947362832730078226024999999 rfl
  have hInt7 : (0 : Int) * 40262203449071947362832730078226025000000 < (7066056151665593435236785447776278073041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7066056151665593435236785447776278073040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G034082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G034082E2LogPositive.lo = N3.frac (-956635948749) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G034082E2LogPositive.hi = N3.frac (-478317974209) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G034082E2LogValue.lo = N3.frac (-956635948749) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G034082E2LogValue.hi = N3.frac (-478317974209) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-956635948749 : Int) * 549755813888 = (-956635948749 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G034082E2LogPositive.lo = q11EdgeS001G034082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-478317974209 : Int) * 274877906944 = (-478317974209 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G034082E2LogPositive.hi = q11EdgeS001G034082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G034082E2AtanMagnitude : Rat := ((79872827626846745929 : Rat) / 26198999190000000000)
def q11EdgeS001G034082E2AtanReduced : Rat := ((26198999190000000000 : Rat) / 79872827626846745929)
def q11EdgeS001G034082E2AtanRatio : Rat := ((24923169133153254071 : Rat) / 345690309697386983716)
def q11EdgeS001G034082E2AtanDown : Rat := ((79271282689 : Rat) / 1099511627776)
def q11EdgeS001G034082E2AtanUp : Rat := ((39635641345 : Rat) / 549755813888)
def q11EdgeS001G034082E2AtanIndex : Nat := 1
theorem q11EdgeS001G034082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G034082E2AtanArgument = q11EdgeS001G034082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G034082E2AtanArgument = N3.frac (79872827626846745929) (26198999190000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (26198999190000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26198999189999999999 rfl
  have hInt5 : (0 : Int) * 26198999190000000000 ≤ (79872827626846745929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79872827626846745929 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G034082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G034082E2AtanMagnitude = N3.frac (79872827626846745929) (26198999190000000000) := rfl
  have hInt8 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79872827626846745929 : Int) * 26198999190000000000 = (79872827626846745929 : Int) * 26198999190000000000 := rfl
  have hBridge11 : q11EdgeS001G034082E2AtanArgument = q11EdgeS001G034082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G034082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G034082E2AtanMagnitude = q11EdgeS001G034082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G034082E2AtanMagnitude = N3.frac (79872827626846745929) (26198999190000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (26198999190000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26198999189999999999 rfl
  have hInt5 : (1 : Int) * 26198999190000000000 < (79872827626846745929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53673828436846745928 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G034082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79872827626846745929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79872827626846745929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 26198999190000000000 * (79872827626846745929 : Int) = (26198999190000000000 : Int) * 1 * (79872827626846745929 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G034082E2AtanMagnitude) = N3.frac (26198999190000000000) (79872827626846745929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G034082E2AtanReduced = N3.frac (26198999190000000000) (79872827626846745929) := rfl
  have hInt14 : (79872827626846745929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79872827626846745929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (26198999190000000000 : Int) * 79872827626846745929 = (26198999190000000000 : Int) * 79872827626846745929 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G034082E2AtanMagnitude) = q11EdgeS001G034082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G034082E2AtanIndex_exact : atIdx q11EdgeS001G034082E2AtanReduced = q11EdgeS001G034082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G034082E2AtanReduced = N3.frac (26198999190000000000) (79872827626846745929) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (79872827626846745929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79872827626846745928 rfl
  have hInt12 : (1 : Int) * 79872827626846745929 ≤ (26198999190000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129719165893153254071 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G034082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (79872827626846745929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79872827626846745928 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (26198999190000000000 : Int) * 8 < (3 : Int) * 79872827626846745929 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30026489360540237786 rfl
  have hBridge25 : q11EdgeS001G034082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G034082E2AtanIndex]
theorem q11EdgeS001G034082E2AtanRatio_exact : (q11EdgeS001G034082E2AtanReduced - (q11EdgeS001G034082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G034082E2AtanReduced * ((q11EdgeS001G034082E2AtanIndex : Rat) / 4)) = q11EdgeS001G034082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G034082E2AtanReduced = N3.frac (26198999190000000000) (79872827626846745929) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G034082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G034082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G034082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G034082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (79872827626846745929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (319491310507386983716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((26198999190000000000 : Int) * 4 - (1 : Int) * 79872827626846745929) * (319491310507386983716 : Int) = (24923169133153254071 : Int) * 79872827626846745929 * 4 := rfl
  have hBridge16 : (q11EdgeS001G034082E2AtanReduced - ((q11EdgeS001G034082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (24923169133153254071) (319491310507386983716) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (79872827626846745929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (79872827626846745929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26198999190000000000 : Int) * (1 : Int) * (79872827626846745929 : Int) = (6549749797500000000 : Int) * 79872827626846745929 * 4 := rfl
  have hBridge22 : (q11EdgeS001G034082E2AtanReduced * ((q11EdgeS001G034082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (6549749797500000000) (79872827626846745929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (79872827626846745929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79872827626846745929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 79872827626846745929 + (6549749797500000000 : Int) * 1) * (79872827626846745929 : Int) = (86422577424346745929 : Int) * 1 * 79872827626846745929 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G034082E2AtanReduced * ((q11EdgeS001G034082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (86422577424346745929) (79872827626846745929) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (319491310507386983716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (79872827626846745929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (345690309697386983716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86422577424346745929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (24923169133153254071 : Int) * 79872827626846745929 * (345690309697386983716 : Int) = (24923169133153254071 : Int) * 319491310507386983716 * (86422577424346745929 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G034082E2AtanReduced - ((q11EdgeS001G034082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G034082E2AtanReduced * ((q11EdgeS001G034082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (24923169133153254071) (345690309697386983716) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G034082E2AtanRatio = N3.frac (24923169133153254071) (345690309697386983716) := rfl
  have hInt35 : (345690309697386983716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (345690309697386983716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (24923169133153254071 : Int) * 345690309697386983716 = (24923169133153254071 : Int) * 345690309697386983716 := rfl
  have hBridge38 : ((q11EdgeS001G034082E2AtanReduced - ((q11EdgeS001G034082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G034082E2AtanReduced * ((q11EdgeS001G034082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G034082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G034082E2AtanDown_exact : rdn q11EdgeS001G034082E2AtanRatio = q11EdgeS001G034082E2AtanDown := by
  have hBridge1 : q11EdgeS001G034082E2AtanRatio = N3.frac (24923169133153254071) (345690309697386983716) := rfl
  have hInt2 : 0 < (345690309697386983716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (79271282689 : Int) * 345690309697386983716 ≤ (24923169133153254071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60371640496432983772 rfl
  have hInt4 : (24923169133153254071 : Int) * 1099511627776 < ((79271282689 : Int)+1) * 345690309697386983716 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285318669200953999943 rfl
  have hBridge5 : (rdn q11EdgeS001G034082E2AtanRatio) = N3.frac (79271282689) 1099511627776 := root129_rdn_cert (79271282689 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G034082E2AtanDown = N3.frac (79271282689) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79271282689 : Int) * 1099511627776 = (79271282689 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G034082E2AtanRatio) = q11EdgeS001G034082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G034082E2AtanUp_exact : rup q11EdgeS001G034082E2AtanRatio = q11EdgeS001G034082E2AtanUp := by
  have hBridge1 : q11EdgeS001G034082E2AtanRatio = N3.frac (24923169133153254071) (345690309697386983716) := rfl
  have hInt2 : 0 < (345690309697386983716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((79271282690 : Int)-1) * 345690309697386983716 < (24923169133153254071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60371640496432983771 rfl
  have hInt4 : (24923169133153254071 : Int) * 1099511627776 ≤ (79271282690 : Int) * 345690309697386983716 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 285318669200953999944 rfl
  have hBridge5 : (rup q11EdgeS001G034082E2AtanRatio) = N3.frac (79271282690) 1099511627776 := root129_rup_cert (79271282690 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G034082E2AtanUp = N3.frac (39635641345) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79271282690 : Int) * 549755813888 = (39635641345 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G034082E2AtanRatio) = q11EdgeS001G034082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G034082E2AtanH0 : Rat := ((8932041119322903446959300816423282753074777992305471786082326389407304415441194532527602260687041156652945959737367075032773 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G034082E2AtanH1 : Rat := ((2459399269957316142703568201780208454051356578588112963032475282613694955332733189260782590332813627 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G034082E2AtanH2 : Rat := ((1219897245164053872128141620253772998791931607771486931494603018973891882693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G034082E2AtanH3 : Rat := ((144106195245595373583943676643550930591328156311615 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G034082E2AtanH4 : Rat := ((13241628589428486762131447 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G034082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G034082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G034082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G034082E2AtanP1 : Rat := ((6283936259159351070721 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G034082E2AtanP2 : Rat := ((39487854909177619023453723109217929143459841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G034082E2AtanP3 : Rat := ((248139163260204824013021971855517531266327845804215455077814415361 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G034082E2AtanP4 : Rat := ((1559290685328262986735469320942808547196719181749346450454382791261900477959303979745281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G034082E2AtanP5 : Rat := ((9798483276103705740106992299553993151705259803236236874193360406198171453452681088620529610280106024197017601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G034082E2AtanP6 : Rat := ((61573044343474583546013696833323090070271200538046728973109654960373152089766759539566159853602126674076190006266291747974232760321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G034082E2AtanH6_exact : hsum (-q11EdgeS001G034082E2AtanDown ^ 2) 6 0 = q11EdgeS001G034082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G034082E2AtanDown = N3.frac (79271282689) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79271282689 : Int) * (79271282689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6283936259159351070721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanDown) = N3.frac (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082E2AtanDown ^ 2) = (q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanDown) := pow_two q11EdgeS001G034082E2AtanDown
  have hBridge8 : (q11EdgeS001G034082E2AtanDown ^ 2) = N3.frac (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082E2AtanDown ^ 2)) = N3.frac (-6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G034082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G034082E2AtanH5_exact : hsum (-q11EdgeS001G034082E2AtanDown ^ 2) 5 1 = q11EdgeS001G034082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G034082E2AtanDown = N3.frac (79271282689) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79271282689 : Int) * (79271282689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6283936259159351070721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanDown) = N3.frac (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082E2AtanDown ^ 2) = (q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanDown) := pow_two q11EdgeS001G034082E2AtanDown
  have hBridge8 : (q11EdgeS001G034082E2AtanDown ^ 2) = N3.frac (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082E2AtanDown ^ 2)) = N3.frac (-6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6283936259159351070721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G034082E2AtanDown ^ 2)) * q11EdgeS001G034082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G034082E2AtanDown ^ 2)) * q11EdgeS001G034082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G034082E2AtanDown ^ 2)) * q11EdgeS001G034082E2AtanH6)) = q11EdgeS001G034082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082E2AtanDown ^ 2) 5 0 q11EdgeS001G034082E2AtanH6 q11EdgeS001G034082E2AtanH5 q11EdgeS001G034082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_15f5715534d75448 : q11EdgeS001G034082E2AtanH4 = N3.frac (13241628589428486762131447) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G034082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082E2AtanH4_exact : hsum (-q11EdgeS001G034082E2AtanDown ^ 2) 4 2 = q11EdgeS001G034082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G034082E2AtanDown = N3.frac (79271282689) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79271282689 : Int) * (79271282689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6283936259159351070721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanDown) = N3.frac (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082E2AtanDown ^ 2) = (q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanDown) := pow_two q11EdgeS001G034082E2AtanDown
  have hBridge8 : (q11EdgeS001G034082E2AtanDown ^ 2) = N3.frac (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082E2AtanDown ^ 2)) = N3.frac (-6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082E2AtanH4 = N3.frac (13241628589428486762131447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_15f5715534d75448
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6283936259159351070721 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6283936259159351070721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G034082E2AtanDown ^ 2)) * q11EdgeS001G034082E2AtanH5) = N3.frac (-6283936259159351070721) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6283936259159351070721 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13241628589428486762131447 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G034082E2AtanDown ^ 2)) * q11EdgeS001G034082E2AtanH5)) = N3.frac (13241628589428486762131447) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13241628589428486762131447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13241628589428486762131447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G034082E2AtanDown ^ 2)) * q11EdgeS001G034082E2AtanH5)) = q11EdgeS001G034082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082E2AtanDown ^ 2) 4 1 q11EdgeS001G034082E2AtanH5 q11EdgeS001G034082E2AtanH4 q11EdgeS001G034082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_39ea573dc7d24d0d : q11EdgeS001G034082E2AtanH3 = N3.frac (144106195245595373583943676643550930591328156311615) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G034082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082E2AtanH3_exact : hsum (-q11EdgeS001G034082E2AtanDown ^ 2) 3 3 = q11EdgeS001G034082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G034082E2AtanDown = N3.frac (79271282689) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79271282689 : Int) * (79271282689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6283936259159351070721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanDown) = N3.frac (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082E2AtanDown ^ 2) = (q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanDown) := pow_two q11EdgeS001G034082E2AtanDown
  have hBridge8 : (q11EdgeS001G034082E2AtanDown ^ 2) = N3.frac (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082E2AtanDown ^ 2)) = N3.frac (-6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082E2AtanH3 = N3.frac (144106195245595373583943676643550930591328156311615) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_39ea573dc7d24d0d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082E2AtanH4 = N3.frac (13241628589428486762131447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_15f5715534d75448
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6283936259159351070721 : Int) * (13241628589428486762131447 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-83209550023430759745874542194441193515595063287 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082E2AtanDown ^ 2)) * q11EdgeS001G034082E2AtanH4) = N3.frac (-83209550023430759745874542194441193515595063287) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-83209550023430759745874542194441193515595063287 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144106195245595373583943676643550930591328156311615 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G034082E2AtanDown ^ 2)) * q11EdgeS001G034082E2AtanH4)) = N3.frac (144106195245595373583943676643550930591328156311615) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144106195245595373583943676643550930591328156311615 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144106195245595373583943676643550930591328156311615 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G034082E2AtanDown ^ 2)) * q11EdgeS001G034082E2AtanH4)) = q11EdgeS001G034082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082E2AtanDown ^ 2) 3 2 q11EdgeS001G034082E2AtanH4 q11EdgeS001G034082E2AtanH3 q11EdgeS001G034082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_19a7dd1981ee5c50 : q11EdgeS001G034082E2AtanH2 = N3.frac (1219897245164053872128141620253772998791931607771486931494603018973891882693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G034082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082E2AtanH2_exact : hsum (-q11EdgeS001G034082E2AtanDown ^ 2) 2 4 = q11EdgeS001G034082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G034082E2AtanDown = N3.frac (79271282689) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79271282689 : Int) * (79271282689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6283936259159351070721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanDown) = N3.frac (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082E2AtanDown ^ 2) = (q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanDown) := pow_two q11EdgeS001G034082E2AtanDown
  have hBridge8 : (q11EdgeS001G034082E2AtanDown ^ 2) = N3.frac (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082E2AtanDown ^ 2)) = N3.frac (-6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082E2AtanH2 = N3.frac (1219897245164053872128141620253772998791931607771486931494603018973891882693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_19a7dd1981ee5c50
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082E2AtanH3 = N3.frac (144106195245595373583943676643550930591328156311615) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_39ea573dc7d24d0d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6283936259159351070721 : Int) * (144106195245595373583943676643550930591328156311615 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-905554145473293654616709552213906535302946552663401296734015704378724415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082E2AtanDown ^ 2)) * q11EdgeS001G034082E2AtanH3) = N3.frac (-905554145473293654616709552213906535302946552663401296734015704378724415) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-905554145473293654616709552213906535302946552663401296734015704378724415 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219897245164053872128141620253772998791931607771486931494603018973891882693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G034082E2AtanDown ^ 2)) * q11EdgeS001G034082E2AtanH3)) = N3.frac (1219897245164053872128141620253772998791931607771486931494603018973891882693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219897245164053872128141620253772998791931607771486931494603018973891882693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219897245164053872128141620253772998791931607771486931494603018973891882693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G034082E2AtanDown ^ 2)) * q11EdgeS001G034082E2AtanH3)) = q11EdgeS001G034082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082E2AtanDown ^ 2) 2 3 q11EdgeS001G034082E2AtanH3 q11EdgeS001G034082E2AtanH2 q11EdgeS001G034082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ba78f5c6e003172c : q11EdgeS001G034082E2AtanH1 = N3.frac (2459399269957316142703568201780208454051356578588112963032475282613694955332733189260782590332813627) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G034082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082E2AtanH1_exact : hsum (-q11EdgeS001G034082E2AtanDown ^ 2) 1 5 = q11EdgeS001G034082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G034082E2AtanDown = N3.frac (79271282689) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79271282689 : Int) * (79271282689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6283936259159351070721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanDown) = N3.frac (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082E2AtanDown ^ 2) = (q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanDown) := pow_two q11EdgeS001G034082E2AtanDown
  have hBridge8 : (q11EdgeS001G034082E2AtanDown ^ 2) = N3.frac (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082E2AtanDown ^ 2)) = N3.frac (-6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082E2AtanH1 = N3.frac (2459399269957316142703568201780208454051356578588112963032475282613694955332733189260782590332813627) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ba78f5c6e003172c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082E2AtanH2 = N3.frac (1219897245164053872128141620253772998791931607771486931494603018973891882693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_19a7dd1981ee5c50
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6283936259159351070721 : Int) * (1219897245164053872128141620253772998791931607771486931494603018973891882693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-7665756531335002462681868845624238314767144733820986256357774420968827943906646015738620078931653 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082E2AtanDown ^ 2)) * q11EdgeS001G034082E2AtanH2) = N3.frac (-7665756531335002462681868845624238314767144733820986256357774420968827943906646015738620078931653) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-7665756531335002462681868845624238314767144733820986256357774420968827943906646015738620078931653 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2459399269957316142703568201780208454051356578588112963032475282613694955332733189260782590332813627 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G034082E2AtanDown ^ 2)) * q11EdgeS001G034082E2AtanH2)) = N3.frac (2459399269957316142703568201780208454051356578588112963032475282613694955332733189260782590332813627) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2459399269957316142703568201780208454051356578588112963032475282613694955332733189260782590332813627 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2459399269957316142703568201780208454051356578588112963032475282613694955332733189260782590332813627 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G034082E2AtanDown ^ 2)) * q11EdgeS001G034082E2AtanH2)) = q11EdgeS001G034082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082E2AtanDown ^ 2) 1 4 q11EdgeS001G034082E2AtanH2 q11EdgeS001G034082E2AtanH1 q11EdgeS001G034082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_47baf1233e191072 : q11EdgeS001G034082E2AtanH0 = N3.frac (8932041119322903446959300816423282753074777992305471786082326389407304415441194532527602260687041156652945959737367075032773) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G034082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082E2AtanH0_exact : hsum (-q11EdgeS001G034082E2AtanDown ^ 2) 0 6 = q11EdgeS001G034082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G034082E2AtanDown = N3.frac (79271282689) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79271282689 : Int) * (79271282689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6283936259159351070721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanDown) = N3.frac (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082E2AtanDown ^ 2) = (q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanDown) := pow_two q11EdgeS001G034082E2AtanDown
  have hBridge8 : (q11EdgeS001G034082E2AtanDown ^ 2) = N3.frac (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082E2AtanDown ^ 2)) = N3.frac (-6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082E2AtanH0 = N3.frac (8932041119322903446959300816423282753074777992305471786082326389407304415441194532527602260687041156652945959737367075032773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_47baf1233e191072
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082E2AtanH1 = N3.frac (2459399269957316142703568201780208454051356578588112963032475282613694955332733189260782590332813627) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ba78f5c6e003172c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6283936259159351070721 : Int) * (2459399269957316142703568201780208454051356578588112963032475282613694955332733189260782590332813627 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-15454708248234816198459114567153391477652579847787685875908281006039594847160206864118888428636429272458531148202989515067 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082E2AtanDown ^ 2)) * q11EdgeS001G034082E2AtanH1) = N3.frac (-15454708248234816198459114567153391477652579847787685875908281006039594847160206864118888428636429272458531148202989515067) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-15454708248234816198459114567153391477652579847787685875908281006039594847160206864118888428636429272458531148202989515067 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8932041119322903446959300816423282753074777992305471786082326389407304415441194532527602260687041156652945959737367075032773 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G034082E2AtanDown ^ 2)) * q11EdgeS001G034082E2AtanH1)) = N3.frac (8932041119322903446959300816423282753074777992305471786082326389407304415441194532527602260687041156652945959737367075032773) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8932041119322903446959300816423282753074777992305471786082326389407304415441194532527602260687041156652945959737367075032773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8932041119322903446959300816423282753074777992305471786082326389407304415441194532527602260687041156652945959737367075032773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G034082E2AtanDown ^ 2)) * q11EdgeS001G034082E2AtanH1)) = q11EdgeS001G034082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082E2AtanDown ^ 2) 0 5 q11EdgeS001G034082E2AtanH1 q11EdgeS001G034082E2AtanH0 q11EdgeS001G034082E2AtanH1_exact hBridge33
theorem q11EdgeS001G034082E2AtanP0_exact : (q11EdgeS001G034082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G034082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G034082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G034082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7ab7bfff4dab5a9d : q11EdgeS001G034082E2AtanP1 = N3.frac (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G034082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082E2AtanP1_exact : (q11EdgeS001G034082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G034082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G034082E2AtanP1 = N3.frac (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7ab7bfff4dab5a9d
  have hBridge2 : q11EdgeS001G034082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G034082E2AtanDown = N3.frac (79271282689) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79271282689 : Int) * (79271282689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6283936259159351070721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanDown) = N3.frac (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082E2AtanDown ^ 2) = (q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanDown) := pow_two q11EdgeS001G034082E2AtanDown
  have hBridge10 : (q11EdgeS001G034082E2AtanDown ^ 2) = N3.frac (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6283936259159351070721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6283936259159351070721 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082E2AtanP0 * (q11EdgeS001G034082E2AtanDown ^ 2)) = N3.frac (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6283936259159351070721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6283936259159351070721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082E2AtanP0 * (q11EdgeS001G034082E2AtanDown ^ 2)) = q11EdgeS001G034082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082E2AtanDown ^ 2) 0 q11EdgeS001G034082E2AtanP0 q11EdgeS001G034082E2AtanP1 q11EdgeS001G034082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cfb6a1b263b6a4da : q11EdgeS001G034082E2AtanP2 = N3.frac (39487854909177619023453723109217929143459841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G034082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082E2AtanP2_exact : (q11EdgeS001G034082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G034082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G034082E2AtanP2 = N3.frac (39487854909177619023453723109217929143459841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cfb6a1b263b6a4da
  have hBridge2 : q11EdgeS001G034082E2AtanP1 = N3.frac (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7ab7bfff4dab5a9d
  have hBridge3 : q11EdgeS001G034082E2AtanDown = N3.frac (79271282689) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79271282689 : Int) * (79271282689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6283936259159351070721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanDown) = N3.frac (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082E2AtanDown ^ 2) = (q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanDown) := pow_two q11EdgeS001G034082E2AtanDown
  have hBridge10 : (q11EdgeS001G034082E2AtanDown ^ 2) = N3.frac (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6283936259159351070721 : Int) * (6283936259159351070721 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (39487854909177619023453723109217929143459841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082E2AtanP1 * (q11EdgeS001G034082E2AtanDown ^ 2)) = N3.frac (39487854909177619023453723109217929143459841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39487854909177619023453723109217929143459841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (39487854909177619023453723109217929143459841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082E2AtanP1 * (q11EdgeS001G034082E2AtanDown ^ 2)) = q11EdgeS001G034082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082E2AtanDown ^ 2) 1 q11EdgeS001G034082E2AtanP1 q11EdgeS001G034082E2AtanP2 q11EdgeS001G034082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f3bdee4fe3897387 : q11EdgeS001G034082E2AtanP3 = N3.frac (248139163260204824013021971855517531266327845804215455077814415361) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G034082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082E2AtanP3_exact : (q11EdgeS001G034082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G034082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G034082E2AtanP3 = N3.frac (248139163260204824013021971855517531266327845804215455077814415361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f3bdee4fe3897387
  have hBridge2 : q11EdgeS001G034082E2AtanP2 = N3.frac (39487854909177619023453723109217929143459841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cfb6a1b263b6a4da
  have hBridge3 : q11EdgeS001G034082E2AtanDown = N3.frac (79271282689) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79271282689 : Int) * (79271282689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6283936259159351070721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanDown) = N3.frac (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082E2AtanDown ^ 2) = (q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanDown) := pow_two q11EdgeS001G034082E2AtanDown
  have hBridge10 : (q11EdgeS001G034082E2AtanDown ^ 2) = N3.frac (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39487854909177619023453723109217929143459841 : Int) * (6283936259159351070721 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (248139163260204824013021971855517531266327845804215455077814415361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082E2AtanP2 * (q11EdgeS001G034082E2AtanDown ^ 2)) = N3.frac (248139163260204824013021971855517531266327845804215455077814415361) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (248139163260204824013021971855517531266327845804215455077814415361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (248139163260204824013021971855517531266327845804215455077814415361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082E2AtanP2 * (q11EdgeS001G034082E2AtanDown ^ 2)) = q11EdgeS001G034082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082E2AtanDown ^ 2) 2 q11EdgeS001G034082E2AtanP2 q11EdgeS001G034082E2AtanP3 q11EdgeS001G034082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8935485d8e3dcb26 : q11EdgeS001G034082E2AtanP4 = N3.frac (1559290685328262986735469320942808547196719181749346450454382791261900477959303979745281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G034082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082E2AtanP4_exact : (q11EdgeS001G034082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G034082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G034082E2AtanP4 = N3.frac (1559290685328262986735469320942808547196719181749346450454382791261900477959303979745281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8935485d8e3dcb26
  have hBridge2 : q11EdgeS001G034082E2AtanP3 = N3.frac (248139163260204824013021971855517531266327845804215455077814415361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f3bdee4fe3897387
  have hBridge3 : q11EdgeS001G034082E2AtanDown = N3.frac (79271282689) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79271282689 : Int) * (79271282689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6283936259159351070721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanDown) = N3.frac (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082E2AtanDown ^ 2) = (q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanDown) := pow_two q11EdgeS001G034082E2AtanDown
  have hBridge10 : (q11EdgeS001G034082E2AtanDown ^ 2) = N3.frac (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (248139163260204824013021971855517531266327845804215455077814415361 : Int) * (6283936259159351070721 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1559290685328262986735469320942808547196719181749346450454382791261900477959303979745281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082E2AtanP3 * (q11EdgeS001G034082E2AtanDown ^ 2)) = N3.frac (1559290685328262986735469320942808547196719181749346450454382791261900477959303979745281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1559290685328262986735469320942808547196719181749346450454382791261900477959303979745281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1559290685328262986735469320942808547196719181749346450454382791261900477959303979745281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082E2AtanP3 * (q11EdgeS001G034082E2AtanDown ^ 2)) = q11EdgeS001G034082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082E2AtanDown ^ 2) 3 q11EdgeS001G034082E2AtanP3 q11EdgeS001G034082E2AtanP4 q11EdgeS001G034082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9006922542c558ff : q11EdgeS001G034082E2AtanP5 = N3.frac (9798483276103705740106992299553993151705259803236236874193360406198171453452681088620529610280106024197017601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G034082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082E2AtanP5_exact : (q11EdgeS001G034082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G034082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G034082E2AtanP5 = N3.frac (9798483276103705740106992299553993151705259803236236874193360406198171453452681088620529610280106024197017601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9006922542c558ff
  have hBridge2 : q11EdgeS001G034082E2AtanP4 = N3.frac (1559290685328262986735469320942808547196719181749346450454382791261900477959303979745281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8935485d8e3dcb26
  have hBridge3 : q11EdgeS001G034082E2AtanDown = N3.frac (79271282689) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79271282689 : Int) * (79271282689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6283936259159351070721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanDown) = N3.frac (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082E2AtanDown ^ 2) = (q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanDown) := pow_two q11EdgeS001G034082E2AtanDown
  have hBridge10 : (q11EdgeS001G034082E2AtanDown ^ 2) = N3.frac (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1559290685328262986735469320942808547196719181749346450454382791261900477959303979745281 : Int) * (6283936259159351070721 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (9798483276103705740106992299553993151705259803236236874193360406198171453452681088620529610280106024197017601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082E2AtanP4 * (q11EdgeS001G034082E2AtanDown ^ 2)) = N3.frac (9798483276103705740106992299553993151705259803236236874193360406198171453452681088620529610280106024197017601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9798483276103705740106992299553993151705259803236236874193360406198171453452681088620529610280106024197017601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (9798483276103705740106992299553993151705259803236236874193360406198171453452681088620529610280106024197017601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082E2AtanP4 * (q11EdgeS001G034082E2AtanDown ^ 2)) = q11EdgeS001G034082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082E2AtanDown ^ 2) 4 q11EdgeS001G034082E2AtanP4 q11EdgeS001G034082E2AtanP5 q11EdgeS001G034082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e0f6dba7ad6af3a0 : q11EdgeS001G034082E2AtanP6 = N3.frac (61573044343474583546013696833323090070271200538046728973109654960373152089766759539566159853602126674076190006266291747974232760321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G034082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082E2AtanP6_exact : (q11EdgeS001G034082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G034082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G034082E2AtanP6 = N3.frac (61573044343474583546013696833323090070271200538046728973109654960373152089766759539566159853602126674076190006266291747974232760321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e0f6dba7ad6af3a0
  have hBridge2 : q11EdgeS001G034082E2AtanP5 = N3.frac (9798483276103705740106992299553993151705259803236236874193360406198171453452681088620529610280106024197017601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9006922542c558ff
  have hBridge3 : q11EdgeS001G034082E2AtanDown = N3.frac (79271282689) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79271282689 : Int) * (79271282689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6283936259159351070721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanDown) = N3.frac (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082E2AtanDown ^ 2) = (q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanDown) := pow_two q11EdgeS001G034082E2AtanDown
  have hBridge10 : (q11EdgeS001G034082E2AtanDown ^ 2) = N3.frac (6283936259159351070721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9798483276103705740106992299553993151705259803236236874193360406198171453452681088620529610280106024197017601 : Int) * (6283936259159351070721 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (61573044343474583546013696833323090070271200538046728973109654960373152089766759539566159853602126674076190006266291747974232760321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082E2AtanP5 * (q11EdgeS001G034082E2AtanDown ^ 2)) = N3.frac (61573044343474583546013696833323090070271200538046728973109654960373152089766759539566159853602126674076190006266291747974232760321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61573044343474583546013696833323090070271200538046728973109654960373152089766759539566159853602126674076190006266291747974232760321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (61573044343474583546013696833323090070271200538046728973109654960373152089766759539566159853602126674076190006266291747974232760321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082E2AtanP5 * (q11EdgeS001G034082E2AtanDown ^ 2)) = q11EdgeS001G034082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082E2AtanDown ^ 2) 5 q11EdgeS001G034082E2AtanP5 q11EdgeS001G034082E2AtanP6 q11EdgeS001G034082E2AtanP5_exact hBridge19
def q11EdgeS001G034082E2AtanSeries : QI := ⟨((11127807513362066889358194021445236357011762346729957761592987565702783051090580581165039652735106339064392337369342418859554404380234110689418814978400700959351 : Rat) / (45045 * 2 ^ 520)), ((11127807513502719877958412816677265009044414653243005809066415527287519347991920120949415375964289314982096872495513713079427727634988903068395598635082087298441 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G034082E2AtanShifted : QI := ⟨((4673437868753090155513551653131556250046715383431954080251339238010537109256974400490120051576138576196872759469759105281717093874241644194560061271085614053633760614790003399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4673437868766503869818422602479301379311929543207465765140687237075906857283585074995676970285448191597717832610834860844387385355391703668480782669069987390390218621112223033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS001G034082E2AtanPositive : QI := ⟨((18487935109693993060154546025386097077617503270724460792747095089596710296901116577612928977414439159888958993387018233565841830104340391738622989309544956753094701111033789127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18487935109707406774533141914700183062150089495446772079542242409144084971648864681956431069553273057952162517182504165507942966928753422911848806368084033854894750879987729721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS001G034082E2AtanValue : QI := ⟨((1378617577441 : Rat) / 1099511627776), ((1378617577443 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1510c2711f2b7e69 : q11EdgeS001G034082E2AtanSeries.lo = N3.frac (11127807513362066889358194021445236357011762346729957761592987565702783051090580581165039652735106339064392337369342418859554404380234110689418814978400700959351) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4eede0eb332d5512 : q11EdgeS001G034082E2AtanSeries.hi = N3.frac (11127807513502719877958412816677265009044414653243005809066415527287519347991920120949415375964289314982096872495513713079427727634988903068395598635082087298441) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082E2AtanSeries_exact : atser q11EdgeS001G034082E2AtanRatio = q11EdgeS001G034082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G034082E2AtanRatio q11EdgeS001G034082E2AtanDown q11EdgeS001G034082E2AtanUp q11EdgeS001G034082E2AtanH0 q11EdgeS001G034082E2AtanP6 q11EdgeS001G034082E2AtanSeries
    q11EdgeS001G034082E2AtanDown_exact q11EdgeS001G034082E2AtanUp_exact q11EdgeS001G034082E2AtanH0_exact q11EdgeS001G034082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082E2AtanDown = N3.frac (79271282689) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G034082E2AtanUp = N3.frac (39635641345) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G034082E2AtanH0 = N3.frac (8932041119322903446959300816423282753074777992305471786082326389407304415441194532527602260687041156652945959737367075032773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_47baf1233e191072
  have hBridge7 : q11EdgeS001G034082E2AtanP6 = N3.frac (61573044343474583546013696833323090070271200538046728973109654960373152089766759539566159853602126674076190006266291747974232760321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e0f6dba7ad6af3a0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (79271282689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79271282689 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G034082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (79271282689 : Int) * (8932041119322903446959300816423282753074777992305471786082326389407304415441194532527602260687041156652945959737367075032773 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (708054356559617859416163252496478541000368910183962920796045831041471123477916828443836764502277910888013212238981237601484022422566597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanH0) = N3.frac (708054356559617859416163252496478541000368910183962920796045831041471123477916828443836764502277910888013212238981237601484022422566597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (79271282689 : Int) * (61573044343474583546013696833323090070271200538046728973109654960373152089766759539566159853602126674076190006266291747974232760321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4880974204173906124762599800740298788231477212746911152319142137758991232233891899536436538173057038512281025910811894565413348231290773383169 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanP6) = N3.frac (4880974204173906124762599800740298788231477212746911152319142137758991232233891899536436538173057038512281025910811894565413348231290773383169) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4880974204173906124762599800740298788231477212746911152319142137758991232233891899536436538173057038512281025910811894565413348231290773383169 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4880974204173906124762599800740298788231477212746911152319142137758991232233891899536436538173057038512281025910811894565413348231290773383169 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanP6) / (13 : Rat)) = N3.frac (4880974204173906124762599800740298788231477212746911152319142137758991232233891899536436538173057038512281025910811894565413348231290773383169) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((708054356559617859416163252496478541000368910183962920796045831041471123477916828443836764502277910888013212238981237601484022422566597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4880974204173906124762599800740298788231477212746911152319142137758991232233891899536436538173057038512281025910811894565413348231290773383169 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11127807513362066889358194021445236357011762346729957761592987565702783051090580581165039652735106339064392337369342418859554404380234110689418814978400700959351 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanH0) - ((q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanP6) / (13 : Rat))) = N3.frac (11127807513362066889358194021445236357011762346729957761592987565702783051090580581165039652735106339064392337369342418859554404380234110689418814978400700959351) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((708054356559617859416163252496478541000368910183962920796045831041471123477916828443836764502277910888013212238981237601484022422566597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4880974204173906124762599800740298788231477212746911152319142137758991232233891899536436538173057038512281025910811894565413348231290773383169 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11127807513362100714509428946614680961828381477000560205730071901797068622745595250974279033605970126569601876654619308967063966306663449003922057823460246320521 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanH0) + ((q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanP6) / (13 : Rat))) = N3.frac (11127807513362100714509428946614680961828381477000560205730071901797068622745595250974279033605970126569601876654619308967063966306663449003922057823460246320521) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((39635641345 : Int) * 1099511627776 - (79271282689 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G034082E2AtanUp - q11EdgeS001G034082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((11127807513362100714509428946614680961828381477000560205730071901797068622745595250974279033605970126569601876654619308967063966306663449003922057823460246320521 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11127807513502719877958412816677265009044414653243005809066415527287519347991920120949415375964289314982096872495513713079427727634988903068395598635082087298441 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanH0) + ((q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G034082E2AtanUp - q11EdgeS001G034082E2AtanDown)) = N3.frac (11127807513502719877958412816677265009044414653243005809066415527287519347991920120949415375964289314982096872495513713079427727634988903068395598635082087298441) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G034082E2AtanSeries.lo = N3.frac (11127807513362066889358194021445236357011762346729957761592987565702783051090580581165039652735106339064392337369342418859554404380234110689418814978400700959351) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1510c2711f2b7e69
  have hBridge52 : q11EdgeS001G034082E2AtanSeries.hi = N3.frac (11127807513502719877958412816677265009044414653243005809066415527287519347991920120949415375964289314982096872495513713079427727634988903068395598635082087298441) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4eede0eb332d5512
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (11127807513362066889358194021445236357011762346729957761592987565702783051090580581165039652735106339064392337369342418859554404380234110689418814978400700959351 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11127807513362066889358194021445236357011762346729957761592987565702783051090580581165039652735106339064392337369342418859554404380234110689418814978400700959351 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanH0) - ((q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanP6) / (13 : Rat))) = q11EdgeS001G034082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (11127807513502719877958412816677265009044414653243005809066415527287519347991920120949415375964289314982096872495513713079427727634988903068395598635082087298441 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11127807513502719877958412816677265009044414653243005809066415527287519347991920120949415375964289314982096872495513713079427727634988903068395598635082087298441 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanH0) + ((q11EdgeS001G034082E2AtanDown * q11EdgeS001G034082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G034082E2AtanUp - q11EdgeS001G034082E2AtanDown)) = q11EdgeS001G034082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_eca745c67329f2b2 : q11EdgeS001G034082E2AtanShifted.lo = N3.frac (4673437868753090155513551653131556250046715383431954080251339238010537109256974400490120051576138576196872759469759105281717093874241644194560061271085614053633760614790003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_05476e00c75bf9d3 : q11EdgeS001G034082E2AtanShifted.hi = N3.frac (4673437868766503869818422602479301379311929543207465765140687237075906857283585074995676970285448191597717832610834860844387385355391703668480782669069987390390218621112223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082E2AtanShifted_exact : atanS q11EdgeS001G034082E2AtanReduced = q11EdgeS001G034082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G034082E2AtanReduced q11EdgeS001G034082E2AtanRatio q11EdgeS001G034082E2AtanIndex q11EdgeS001G034082E2AtanSeries q11EdgeS001G034082E2AtanShifted
    q11EdgeS001G034082E2AtanIndex_exact q11EdgeS001G034082E2AtanRatio_exact q11EdgeS001G034082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G034082E2AtanSeries.lo = N3.frac (11127807513362066889358194021445236357011762346729957761592987565702783051090580581165039652735106339064392337369342418859554404380234110689418814978400700959351) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1510c2711f2b7e69
  have hBridge9 : q11EdgeS001G034082E2AtanSeries.hi = N3.frac (11127807513502719877958412816677265009044414653243005809066415527287519347991920120949415375964289314982096872495513713079427727634988903068395598635082087298441) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4eede0eb332d5512
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11127807513362066889358194021445236357011762346729957761592987565702783051090580581165039652735106339064392337369342418859554404380234110689418814978400700959351 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4673437868753090155513551653131556250046715383431954080251339238010537109256974400490120051576138576196872759469759105281717093874241644194560061271085614053633760614790003399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G034082E2AtanSeries.lo) = N3.frac (4673437868753090155513551653131556250046715383431954080251339238010537109256974400490120051576138576196872759469759105281717093874241644194560061271085614053633760614790003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11127807513502719877958412816677265009044414653243005809066415527287519347991920120949415375964289314982096872495513713079427727634988903068395598635082087298441 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4673437868766503869818422602479301379311929543207465765140687237075906857283585074995676970285448191597717832610834860844387385355391703668480782669069987390390218621112223033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G034082E2AtanSeries.hi) = N3.frac (4673437868766503869818422602479301379311929543207465765140687237075906857283585074995676970285448191597717832610834860844387385355391703668480782669069987390390218621112223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G034082E2AtanShifted.lo = N3.frac (4673437868753090155513551653131556250046715383431954080251339238010537109256974400490120051576138576196872759469759105281717093874241644194560061271085614053633760614790003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eca745c67329f2b2
  have hBridge21 : q11EdgeS001G034082E2AtanShifted.hi = N3.frac (4673437868766503869818422602479301379311929543207465765140687237075906857283585074995676970285448191597717832610834860844387385355391703668480782669069987390390218621112223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05476e00c75bf9d3
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4673437868753090155513551653131556250046715383431954080251339238010537109256974400490120051576138576196872759469759105281717093874241644194560061271085614053633760614790003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4673437868753090155513551653131556250046715383431954080251339238010537109256974400490120051576138576196872759469759105281717093874241644194560061271085614053633760614790003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G034082E2AtanSeries.lo) = q11EdgeS001G034082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4673437868766503869818422602479301379311929543207465765140687237075906857283585074995676970285448191597717832610834860844387385355391703668480782669069987390390218621112223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4673437868766503869818422602479301379311929543207465765140687237075906857283585074995676970285448191597717832610834860844387385355391703668480782669069987390390218621112223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G034082E2AtanSeries.hi) = q11EdgeS001G034082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G034082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1f8cfe1d2b4fc55e : q11EdgeS001G034082E2AtanPositive.lo = N3.frac (18487935109693993060154546025386097077617503270724460792747095089596710296901116577612928977414439159888958993387018233565841830104340391738622989309544956753094701111033789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f8e3da6254861f3 : q11EdgeS001G034082E2AtanPositive.hi = N3.frac (18487935109707406774533141914700183062150089495446772079542242409144084971648864681956431069553273057952162517182504165507942966928753422911848806368084033854894750879987729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082E2AtanPositive_exact : atanP q11EdgeS001G034082E2AtanMagnitude = q11EdgeS001G034082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G034082E2AtanMagnitude q11EdgeS001G034082E2AtanReduced q11EdgeS001G034082E2AtanShifted q11EdgeS001G034082E2AtanPositive
    q11EdgeS001G034082E2AtanReduced_exact q11EdgeS001G034082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082E2AtanMagnitude = N3.frac (79872827626846745929) (26198999190000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26198999190000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26198999189999999999 rfl
  have hInt7 : (1 : Int) * 26198999190000000000 < (79872827626846745929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53673828436846745928 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G034082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G034082E2AtanShifted.lo = N3.frac (4673437868753090155513551653131556250046715383431954080251339238010537109256974400490120051576138576196872759469759105281717093874241644194560061271085614053633760614790003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eca745c67329f2b2
  have hBridge24 : q11EdgeS001G034082E2AtanShifted.hi = N3.frac (4673437868766503869818422602479301379311929543207465765140687237075906857283585074995676970285448191597717832610834860844387385355391703668480782669069987390390218621112223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05476e00c75bf9d3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4673437868766503869818422602479301379311929543207465765140687237075906857283585074995676970285448191597717832610834860844387385355391703668480782669069987390390218621112223033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18487935109693993060154546025386097077617503270724460792747095089596710296901116577612928977414439159888958993387018233565841830104340391738622989309544956753094701111033789127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G034082E2AtanShifted.hi) = N3.frac (18487935109693993060154546025386097077617503270724460792747095089596710296901116577612928977414439159888958993387018233565841830104340391738622989309544956753094701111033789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4673437868753090155513551653131556250046715383431954080251339238010537109256974400490120051576138576196872759469759105281717093874241644194560061271085614053633760614790003399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18487935109707406774533141914700183062150089495446772079542242409144084971648864681956431069553273057952162517182504165507942966928753422911848806368084033854894750879987729721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G034082E2AtanShifted.lo) = N3.frac (18487935109707406774533141914700183062150089495446772079542242409144084971648864681956431069553273057952162517182504165507942966928753422911848806368084033854894750879987729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G034082E2AtanPositive.lo = N3.frac (18487935109693993060154546025386097077617503270724460792747095089596710296901116577612928977414439159888958993387018233565841830104340391738622989309544956753094701111033789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f8cfe1d2b4fc55e
  have hBridge46 : q11EdgeS001G034082E2AtanPositive.hi = N3.frac (18487935109707406774533141914700183062150089495446772079542242409144084971648864681956431069553273057952162517182504165507942966928753422911848806368084033854894750879987729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f8e3da6254861f3
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18487935109693993060154546025386097077617503270724460792747095089596710296901116577612928977414439159888958993387018233565841830104340391738622989309544956753094701111033789127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18487935109693993060154546025386097077617503270724460792747095089596710296901116577612928977414439159888958993387018233565841830104340391738622989309544956753094701111033789127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G034082E2AtanShifted.hi) = q11EdgeS001G034082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18487935109707406774533141914700183062150089495446772079542242409144084971648864681956431069553273057952162517182504165507942966928753422911848806368084033854894750879987729721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18487935109707406774533141914700183062150089495446772079542242409144084971648864681956431069553273057952162517182504165507942966928753422911848806368084033854894750879987729721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G034082E2AtanShifted.lo) = q11EdgeS001G034082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G034082E2AtanValue_exact : atanI q11EdgeS001G034082E2AtanArgument = q11EdgeS001G034082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G034082E2AtanArgument q11EdgeS001G034082E2AtanMagnitude q11EdgeS001G034082E2AtanPositive q11EdgeS001G034082E2AtanValue
    q11EdgeS001G034082E2AtanMagnitude_exact q11EdgeS001G034082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082E2AtanArgument = N3.frac (79872827626846745929) (26198999190000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26198999190000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26198999189999999999 rfl
  have hInt7 : (0 : Int) * 26198999190000000000 ≤ (79872827626846745929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79872827626846745929 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G034082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G034082E2AtanPositive.lo = N3.frac (18487935109693993060154546025386097077617503270724460792747095089596710296901116577612928977414439159888958993387018233565841830104340391738622989309544956753094701111033789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f8cfe1d2b4fc55e
  have hBridge10 : q11EdgeS001G034082E2AtanPositive.hi = N3.frac (18487935109707406774533141914700183062150089495446772079542242409144084971648864681956431069553273057952162517182504165507942966928753422911848806368084033854894750879987729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f8e3da6254861f3
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1378617577441 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18487935109693993060154546025386097077617503270724460792747095089596710296901116577612928977414439159888958993387018233565841830104340391738622989309544956753094701111033789127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 705432826076285027662271595524458782134990829007718414518659762573274950344780268609447865932744325088014676064094949636670678959238592367569626266105872072957197164899991552 rfl
  have hInt13 : (18487935109693993060154546025386097077617503270724460792747095089596710296901116577612928977414439159888958993387018233565841830104340391738622989309544956753094701111033789127 : Int) * 1099511627776 < ((1378617577441 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14039555167191886025812141393835461599024873267393266929708826205015759735560076263862242264949290950798154392588499390224348453151702160641148726260238319927042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS001G034082E2AtanPositive.lo) = N3.frac (1378617577441) 1099511627776 := root129_rdn_cert (1378617577441 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1378617577443 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18487935109707406774533141914700183062150089495446772079542242409144084971648864681956431069553273057952162517182504165507942966928753422911848806368084033854894750879987729721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 708979763740416567220863585215976860478143261716336643548325974239320661582204912168550377010869226755732357979474545206118947868046982220740218444702861213317128443444330495 rfl
  have hInt17 : (18487935109707406774533141914700183062150089495446772079542242409144084971648864681956431069553273057952162517182504165507942966928753422911848806368084033854894750879987729721 : Int) * 1099511627776 ≤ (1378617577443 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14036008229527754486253549404143943520681720834684648700679159993349714024322651620303139753871166049130436710673119794654900184242893770787978134081641330786682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS001G034082E2AtanPositive.hi) = N3.frac (1378617577443) 1099511627776 := root129_rup_cert (1378617577443 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G034082E2AtanValue.lo = N3.frac (1378617577441) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G034082E2AtanValue.hi = N3.frac (1378617577443) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1378617577441 : Int) * 1099511627776 = (1378617577441 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G034082E2AtanPositive.lo) = q11EdgeS001G034082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1378617577443 : Int) * 1099511627776 = (1378617577443 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G034082E2AtanPositive.hi) = q11EdgeS001G034082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G034082E2 : EV := ⟨⟨((-79808800581 : Rat) / 137438953472), ((-638470404515 : Rat) / 1099511627776)⟩, ⟨((-956635948749 : Rat) / 1099511627776), ((-478317974209 : Rat) / 549755813888)⟩, ⟨((1378617577441 : Rat) / 1099511627776), ((1378617577443 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G034082E2AtU_exact : edge q11EdgeS001G034082E2U q11EdgeS001G034082Y = q11EdgeS001G034082E2 := by
  refine q11Edge082_exact q11EdgeS001G034082E2U q11EdgeS001G034082Y q11EdgeS001G034082E2LogArgument q11EdgeS001G034082E2AtanArgument q11EdgeS001G034082E2LogValue q11EdgeS001G034082E2AtanValue q11EdgeS001G034082E2
    q11EdgeS001G034082E2LogArgument_exact q11EdgeS001G034082E2AtanArgument_exact q11EdgeS001G034082E2LogValue_exact q11EdgeS001G034082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082E2U = N3.frac (79872827626846745929) (200654437900266605000) := rfl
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
  have hInt18 : (0 : Int) * 200654437900266605000 ≤ (79872827626846745929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79872827626846745929 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G034082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40130887580053321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40130887580053320 rfl
  have hInt22 : (0 : Int) * 40130887580053321 ≤ (5239799838000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5239799838000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G034082E2LogValue.lo = N3.frac (-956635948749) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G034082E2LogValue.hi = N3.frac (-478317974209) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-956635948749 : Int) * (1099511627776 : Int) = (-956635948749 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082E2LogValue.lo) = N3.frac (-956635948749) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-478317974209 : Int) * (549755813888 : Int) = (-478317974209 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082E2LogValue.hi) = N3.frac (-478317974209) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G034082E2AtanValue.lo = N3.frac (1378617577441) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G034082E2AtanValue.hi = N3.frac (1378617577443) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-956635948749 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2056147576525 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2056147576525) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (8824875505448017696316928819200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (79872827626846745929 : Int) * (-2056147576525 : Int) * (8824875505448017696316928819200 : Int) = (-6569212838205600146779830388669 : Int) * 200654437900266605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082E2LogValue.lo) - (1 : Rat))) = N3.frac (-6569212838205600146779830388669) (8824875505448017696316928819200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (344721699431563191262380032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5239799838000000 : Int) * (1378617577441 : Int) * (344721699431563191262380032 : Int) = (56435001241713314488734375 : Int) * 40130887580053321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G034082Y * q11EdgeS001G034082E2AtanValue.lo) = N3.frac (56435001241713314488734375) (344721699431563191262380032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8824875505448017696316928819200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (344721699431563191262380032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (8824875505448017696316928819200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-6569212838205600146779830388669 : Int) * 344721699431563191262380032 + (56435001241713314488734375 : Int) * 8824875505448017696316928819200) * (8824875505448017696316928819200 : Int) = (-5124476806417739295868230388669 : Int) * 8824875505448017696316928819200 * 344721699431563191262380032 := rfl
  have hBridge57 : ((q11EdgeS001G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082E2AtanValue.lo)) = N3.frac (-5124476806417739295868230388669) (8824875505448017696316928819200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-478317974209 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-1028073788097 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082E2LogValue.hi) - (1 : Rat)) = N3.frac (-1028073788097) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110310943818100221203961610240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (79872827626846745929 : Int) * (-1028073788097 : Int) * (110310943818100221203961610240000 : Int) = (-82115160464351048862504743407113 : Int) * 200654437900266605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082E2LogValue.hi) - (1 : Rat))) = N3.frac (-82115160464351048862504743407113) (110310943818100221203961610240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (344721699431563191262380032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5239799838000000 : Int) * (1378617577443 : Int) * (344721699431563191262380032 : Int) = (56435001241795186361203125 : Int) * 40130887580053321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G034082Y * q11EdgeS001G034082E2AtanValue.hi) = N3.frac (56435001241795186361203125) (344721699431563191262380032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110310943818100221203961610240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (344721699431563191262380032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110310943818100221203961610240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-82115160464351048862504743407113 : Int) * 344721699431563191262380032 + (56435001241795186361203125 : Int) * 110310943818100221203961610240000) * (110310943818100221203961610240000 : Int) = (-64055960066976589226919743407113 : Int) * 110310943818100221203961610240000 * 344721699431563191262380032 := rfl
  have hBridge77 : ((q11EdgeS001G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082E2AtanValue.hi)) = N3.frac (-64055960066976589226919743407113) (110310943818100221203961610240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8824875505448017696316928819200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-638470404648 : Int) * 8824875505448017696316928819200 ≤ (-5124476806417739295868230388669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6892810454856256597195495571456 rfl
  have hInt80 : (-5124476806417739295868230388669 : Int) * 1099511627776 < ((-638470404648 : Int)+1) * 8824875505448017696316928819200 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1932065050591761099121433247743 rfl
  have hBridge81 : (rdn ((q11EdgeS001G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082E2AtanValue.lo))) = N3.frac (-638470404648) 1099511627776 := root129_rdn_cert (-638470404648 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110310943818100221203961610240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-638470404515 : Int)-1) * 110310943818100221203961610240000 < (-64055960066976589226919743407113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88314150947417319600468957069311 rfl
  have hInt84 : (-64055960066976589226919743407113 : Int) * 1099511627776 ≤ (-638470404515 : Int) * 110310943818100221203961610240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21996792870682901603492653170688 rfl
  have hBridge85 : (rup ((q11EdgeS001G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082E2AtanValue.hi))) = N3.frac (-638470404515) 1099511627776 := root129_rup_cert (-638470404515 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G034082E2.g.lo = N3.frac (-79808800581) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-638470404648 : Int) * 137438953472 = (-79808800581 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082E2AtanValue.lo))) = q11EdgeS001G034082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G034082E2.g.hi = N3.frac (-638470404515) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-638470404515 : Int) * 1099511627776 = (-638470404515 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082E2AtanValue.hi))) = q11EdgeS001G034082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G034082E2.l.lo = N3.frac (-956635948749) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-956635948749 : Int) * 1099511627776 = (-956635948749 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082E2LogValue.lo) = q11EdgeS001G034082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G034082E2.l.hi = N3.frac (-478317974209) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-478317974209 : Int) * 549755813888 = (-478317974209 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082E2LogValue.hi) = q11EdgeS001G034082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G034082E2.a.lo = N3.frac (1378617577441) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1378617577441 : Int) * 1099511627776 = (1378617577441 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G034082E2AtanValue.lo = q11EdgeS001G034082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G034082E2.a.hi = N3.frac (1378617577443) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1378617577443 : Int) * 1099511627776 = (1378617577443 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G034082E2AtanValue.hi = q11EdgeS001G034082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G034082E2_exact : edge (q11EdgeS001G034082X - 2) q11EdgeS001G034082Y = q11EdgeS001G034082E2 := by
  rw [q11EdgeS001G034082E2U_exact]
  exact q11EdgeS001G034082E2AtU_exact

end Li2Lean.P0.Q11Data
end
