/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G015.Coordinates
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
def q11EdgeS000G015082E2U : Rat := ((2030480386952561583329 : Rat) / 5000706731023829605000)
def q11EdgeS000G015082E2LogArgument : Rat := ((4141381442609348377623151740022251410722241 : Rat) / 25007067809707036093241710360074456025000000)
def q11EdgeS000G015082E2AtanArgument : Rat := ((2030480386952561583329 : Rat) / 136128030950000000000)
theorem q11EdgeS000G015082E2U_exact : q11EdgeS000G015082X - 2 = q11EdgeS000G015082E2U := by
  have hBridge1 : q11EdgeS000G015082X = N3.frac (12031893849000220793329) (5000706731023829605000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031893849000220793329 : Int) * 1 - (2 : Int) * 5000706731023829605000) * (5000706731023829605000 : Int) = (2030480386952561583329 : Int) * 5000706731023829605000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G015082X - (2 : Rat)) = N3.frac (2030480386952561583329) (5000706731023829605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G015082E2U = N3.frac (2030480386952561583329) (5000706731023829605000) := rfl
  have hInt9 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2030480386952561583329 : Int) * 5000706731023829605000 = (2030480386952561583329 : Int) * 5000706731023829605000 := rfl
  have hBridge12 : (q11EdgeS000G015082X - (2 : Rat)) = q11EdgeS000G015082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G015082E2LogArgument_exact : q11EdgeS000G015082E2U ^ 2 + q11EdgeS000G015082Y ^ 2 = q11EdgeS000G015082E2LogArgument := by
  have hBridge1 : q11EdgeS000G015082E2U = N3.frac (2030480386952561583329) (5000706731023829605000) := rfl
  have hInt2 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2030480386952561583329 : Int) * (2030480386952561583329 : Int) * (25007067809707036093241710360074456025000000 : Int) = (4122850601799024219720651740022251410722241 : Int) * 5000706731023829605000 * 5000706731023829605000 := rfl
  have hBridge6 : (q11EdgeS000G015082E2U * q11EdgeS000G015082E2U) = N3.frac (4122850601799024219720651740022251410722241) (25007067809707036093241710360074456025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082E2U ^ 2) = (q11EdgeS000G015082E2U * q11EdgeS000G015082E2U) := pow_two q11EdgeS000G015082E2U
  have hBridge8 : (q11EdgeS000G015082E2U ^ 2) = N3.frac (4122850601799024219720651740022251410722241) (25007067809707036093241710360074456025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082Y = N3.frac (27225606190000000) (1000141346204765921) := rfl
  have hInt10 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000282712388281443729668414402978241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27225606190000000 : Int) * (27225606190000000 : Int) * (1000282712388281443729668414402978241 : Int) = (741233632412966316100000000000000 : Int) * 1000141346204765921 * 1000141346204765921 := rfl
  have hBridge14 : (q11EdgeS000G015082Y * q11EdgeS000G015082Y) = N3.frac (741233632412966316100000000000000) (1000282712388281443729668414402978241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G015082Y ^ 2) = (q11EdgeS000G015082Y * q11EdgeS000G015082Y) := pow_two q11EdgeS000G015082Y
  have hBridge16 : (q11EdgeS000G015082Y ^ 2) = N3.frac (741233632412966316100000000000000) (1000282712388281443729668414402978241) := hBridge15.trans hBridge14
  have hInt17 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000282712388281443729668414402978241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4122850601799024219720651740022251410722241 : Int) * 1000282712388281443729668414402978241 + (741233632412966316100000000000000 : Int) * 25007067809707036093241710360074456025000000) * (25007067809707036093241710360074456025000000 : Int) = (4141381442609348377623151740022251410722241 : Int) * 25007067809707036093241710360074456025000000 * 1000282712388281443729668414402978241 := rfl
  have hBridge21 : ((q11EdgeS000G015082E2U ^ 2) + (q11EdgeS000G015082Y ^ 2)) = N3.frac (4141381442609348377623151740022251410722241) (25007067809707036093241710360074456025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G015082E2LogArgument = N3.frac (4141381442609348377623151740022251410722241) (25007067809707036093241710360074456025000000) := rfl
  have hInt23 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4141381442609348377623151740022251410722241 : Int) * 25007067809707036093241710360074456025000000 = (4141381442609348377623151740022251410722241 : Int) * 25007067809707036093241710360074456025000000 := rfl
  have hBridge26 : ((q11EdgeS000G015082E2U ^ 2) + (q11EdgeS000G015082Y ^ 2)) = q11EdgeS000G015082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G015082E2AtanArgument_exact : q11EdgeS000G015082E2U / q11EdgeS000G015082Y = q11EdgeS000G015082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G015082E2U = N3.frac (2030480386952561583329) (5000706731023829605000) := rfl
  have hBridge2 : q11EdgeS000G015082Y = N3.frac (27225606190000000) (1000141346204765921) := rfl
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (27225606190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2030480386952561583329 : Int) * 1000141346204765921 * (136128030950000000000 : Int) = (2030480386952561583329 : Int) * 5000706731023829605000 * (27225606190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G015082E2U / q11EdgeS000G015082Y) = N3.frac (2030480386952561583329) (136128030950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G015082E2AtanArgument = N3.frac (2030480386952561583329) (136128030950000000000) := rfl
  have hInt10 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2030480386952561583329 : Int) * 136128030950000000000 = (2030480386952561583329 : Int) * 136128030950000000000 := rfl
  have hBridge13 : (q11EdgeS000G015082E2U / q11EdgeS000G015082Y) = q11EdgeS000G015082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G015082E2LogK : Int := -3
def q11EdgeS000G015082E2LogDown : Rat := ((728353613603 : Rat) / 549755813888)
def q11EdgeS000G015082E2LogUp : Rat := ((1456707227207 : Rat) / 1099511627776)
def q11EdgeS000G015082E2LogY : Rat := ((178597799715 : Rat) / 1278109427491)
theorem q11EdgeS000G015082E2LogK_exact : logRed q11EdgeS000G015082E2LogArgument = q11EdgeS000G015082E2LogK := by
  have hBridge1 : q11EdgeS000G015082E2LogArgument = N3.frac (4141381442609348377623151740022251410722241) (25007067809707036093241710360074456025000000) := rfl
  have hInt2 : (25007067809707036093241710360074456025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1870934600225555512422143590266408657168639 : Int) * 4141381442609348377623151740022251410722241 + (309842557019108121599348124634868207195725 : Int) * 25007067809707036093241710360074456025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G015082E2LogArgument.num = (4141381442609348377623151740022251410722241 : Int) ∧ q11EdgeS000G015082E2LogArgument.den = (25007067809707036093241710360074456025000000 : Nat) := N3.canonical hInt2 (-1870934600225555512422143590266408657168639) (309842557019108121599348124634868207195725) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4141381442609348377623151740022251410722241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4141381442609348377623151740022251410722241 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4141381442609348377623151740022251410722241 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25007067809707036093241710360074456025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25007067809707036093241710360074456025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25007067809707036093241710360074456025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3125883476213379511655213795009307003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4141381442609348377623151740022251410722241 : Int) * 8 * (3125883476213379511655213795009307003125000 : Int) = (4141381442609348377623151740022251410722241 : Int) * 25007067809707036093241710360074456025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G015082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4141381442609348377623151740022251410722241) (3125883476213379511655213795009307003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3125883476213379511655213795009307003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125883476213379511655213795009307003124999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (4141381442609348377623151740022251410722241 : Int) * 3 ≤ (4 : Int) * 3125883476213379511655213795009307003125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79389577025472913751399959970473780333277 rfl
  have hBridge43 : (q11EdgeS000G015082E2LogArgument / pow2z (-3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (3125883476213379511655213795009307003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125883476213379511655213795009307003124999 rfl
  have hInt46 : (2 : Int) * 3125883476213379511655213795009307003125000 ≤ (4141381442609348377623151740022251410722241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6172377375401286109559027630048140225916723 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G015082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS000G015082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G015082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4141381442609348377623151740022251410722241 : Int) - (Nat.log2 25007067809707036093241710360074456025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS000G015082E2LogArgument (-3) he hBridge43 hBridge47
theorem q11EdgeS000G015082E2LogDown_exact : rdn (q11EdgeS000G015082E2LogArgument / pow2z q11EdgeS000G015082E2LogK) = q11EdgeS000G015082E2LogDown := by
  have hInt1 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt2 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G015082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G015082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G015082E2LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G015082E2LogArgument = N3.frac (4141381442609348377623151740022251410722241) (25007067809707036093241710360074456025000000) := rfl
  have hInt11 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3125883476213379511655213795009307003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4141381442609348377623151740022251410722241 : Int) * 8 * (3125883476213379511655213795009307003125000 : Int) = (4141381442609348377623151740022251410722241 : Int) * 25007067809707036093241710360074456025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G015082E2LogArgument / pow2z q11EdgeS000G015082E2LogK) = N3.frac (4141381442609348377623151740022251410722241) (3125883476213379511655213795009307003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (3125883476213379511655213795009307003125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1456707227206 : Int) * 3125883476213379511655213795009307003125000 ≤ (4141381442609348377623151740022251410722241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 879234733259456754184329577707214697816016 rfl
  have hInt19 : (4141381442609348377623151740022251410722241 : Int) * 1099511627776 < ((1456707227206 : Int)+1) * 3125883476213379511655213795009307003125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2246648742953922757470884217302092305308983 rfl
  have hBridge20 : (rdn (q11EdgeS000G015082E2LogArgument / pow2z q11EdgeS000G015082E2LogK)) = N3.frac (1456707227206) 1099511627776 := root129_rdn_cert (1456707227206 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G015082E2LogDown = N3.frac (728353613603) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1456707227206 : Int) * 549755813888 = (728353613603 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G015082E2LogArgument / pow2z q11EdgeS000G015082E2LogK)) = q11EdgeS000G015082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G015082E2LogUp_exact : rup (q11EdgeS000G015082E2LogArgument / pow2z q11EdgeS000G015082E2LogK) = q11EdgeS000G015082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt10 : (-(-3 : Int)).toNat = 3 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 3 = 8 := rfl
  have hBridge12 : (2 : Rat) ^ 3 = 8 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-3 : Int) = ((1 : Rat) / (8 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS000G015082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G015082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G015082E2LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G015082E2LogArgument = N3.frac (4141381442609348377623151740022251410722241) (25007067809707036093241710360074456025000000) := rfl
  have hInt18 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3125883476213379511655213795009307003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4141381442609348377623151740022251410722241 : Int) * 8 * (3125883476213379511655213795009307003125000 : Int) = (4141381442609348377623151740022251410722241 : Int) * 25007067809707036093241710360074456025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G015082E2LogArgument / pow2z q11EdgeS000G015082E2LogK) = N3.frac (4141381442609348377623151740022251410722241) (3125883476213379511655213795009307003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (3125883476213379511655213795009307003125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1456707227207 : Int)-1) * 3125883476213379511655213795009307003125000 < (4141381442609348377623151740022251410722241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 879234733259456754184329577707214697816015 rfl
  have hInt26 : (4141381442609348377623151740022251410722241 : Int) * 1099511627776 ≤ (1456707227207 : Int) * 3125883476213379511655213795009307003125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2246648742953922757470884217302092305308984 rfl
  have hBridge27 : (rup (q11EdgeS000G015082E2LogArgument / pow2z q11EdgeS000G015082E2LogK)) = N3.frac (1456707227207) 1099511627776 := root129_rup_cert (1456707227207 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G015082E2LogUp = N3.frac (1456707227207) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1456707227207 : Int) * 1099511627776 = (1456707227207 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G015082E2LogArgument / pow2z q11EdgeS000G015082E2LogK)) = q11EdgeS000G015082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G015082E2LogY_exact : logCoordinate q11EdgeS000G015082E2LogDown = q11EdgeS000G015082E2LogY := by
  have hBridge1 : q11EdgeS000G015082E2LogDown = N3.frac (728353613603) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((728353613603 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (178597799715 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G015082E2LogDown - (1 : Rat)) = N3.frac (178597799715) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((728353613603 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1278109427491 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G015082E2LogDown + (1 : Rat)) = N3.frac (1278109427491) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1278109427491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1278109427491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (178597799715 : Int) * 549755813888 * (1278109427491 : Int) = (178597799715 : Int) * 549755813888 * (1278109427491 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G015082E2LogDown - (1 : Rat)) / (q11EdgeS000G015082E2LogDown + (1 : Rat))) = N3.frac (178597799715) (1278109427491) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G015082E2LogDown = ((q11EdgeS000G015082E2LogDown - (1 : Rat)) / (q11EdgeS000G015082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G015082E2LogDown = N3.frac (178597799715) (1278109427491) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G015082E2LogY = N3.frac (178597799715) (1278109427491) := rfl
  have hInt23 : (1278109427491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1278109427491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (178597799715 : Int) * 1278109427491 = (178597799715 : Int) * 1278109427491 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G015082E2LogDown = q11EdgeS000G015082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G015082E2LogH0 : Rat := ((901616834974616054637577843545325684491341205331134478380923682703940773235773119225834446437244478371554616100468482950652 : Rat) / 895717600157843250125940550957043407433173912699601740984112104379334562850525974009067653070684503762500408594302652073877)
def q11EdgeS000G015082E2LogH1 : Rat := ((554836124834819476108053350639028793307533955024227705866150492612360732670161630037851076447585037 : Rat) / 1644963576418102282272610259530529070933755104504706844691089404141242025605688303076637740591412551)
def q11EdgeS000G015082E2LogH2 : Rat := ((340413264749640501608219270679204334067390977760948699111744758478637460832 : Rat) / 1678297544316174562536220957817310442968760776055591094224255671237474629785)
def q11EdgeS000G015082E2LogH3 : Rat := ((29806752642165803373342765438164531322089010250471 : Rat) / 205476840044641751132805958529795533336803412575197)
def q11EdgeS000G015082E2LogH4 : Rat := ((18256275361622442938836916 : Rat) / 161722807155495806868953019)
def q11EdgeS000G015082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G015082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G015082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G015082E2LogP1 : Rat := ((31897174063039254081225 : Rat) / 1633563708641371786555081)
def q11EdgeS000G015082E2LogP2 : Rat := ((1017429713207824116492035471417242818897500625 : Rat) / 2668530390190152612114363097789552380997446916561)
def q11EdgeS000G015082E2LogP3 : Rat := ((32453132659098074205838632768140347716370956806754839829483238265625 : Rat) / 4359214400821232629964210280044962189529248768975561283699365379837596441)
def q11EdgeS000G015082E2LogP4 : Rat := ((1035163221318155231437131296335425258982352491744371949009435411410871254669029871875390625 : Rat) / 7121054443368408148366278179785840133912359759760635691303417333944770673617698281717046496066721)
def q11EdgeS000G015082E2LogP5 : Rat := ((33018781454041624100374982117617885344274292002353012483721036465551604756592160910634718770825907301672353515625 : Rat) / 11632696105946016235401825337104459836794466398696126506287170186744604712344493168948930559359539009902602709016917559401)
def q11EdgeS000G015082E2LogP6 : Rat := ((1053205819389018040706024061693137064849296667389959724912601587119629264785658852875364577482671696688280743408314782377614258056640625 : Rat) / 19002750192327218213254136907317997176412863448170866880563986974759556091686472999097671226548351598546892274930277141751773152519600075975866481)
theorem q11EdgeS000G015082E2LogH6_exact : hsum (q11EdgeS000G015082E2LogY ^ 2) 6 0 = q11EdgeS000G015082E2LogH6 := by
  have hBridge1 : q11EdgeS000G015082E2LogY = N3.frac (178597799715) (1278109427491) := rfl
  have hInt2 : (1278109427491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1278109427491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1633563708641371786555081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178597799715 : Int) * (178597799715 : Int) * (1633563708641371786555081 : Int) = (31897174063039254081225 : Int) * 1278109427491 * 1278109427491 := rfl
  have hBridge6 : (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogY) = N3.frac (31897174063039254081225) (1633563708641371786555081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082E2LogY ^ 2) = (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogY) := pow_two q11EdgeS000G015082E2LogY
  have hBridge8 : (q11EdgeS000G015082E2LogY ^ 2) = N3.frac (31897174063039254081225) (1633563708641371786555081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G015082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G015082E2LogH5_exact : hsum (q11EdgeS000G015082E2LogY ^ 2) 5 1 = q11EdgeS000G015082E2LogH5 := by
  have hBridge1 : q11EdgeS000G015082E2LogY = N3.frac (178597799715) (1278109427491) := rfl
  have hInt2 : (1278109427491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1278109427491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1633563708641371786555081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178597799715 : Int) * (178597799715 : Int) * (1633563708641371786555081 : Int) = (31897174063039254081225 : Int) * 1278109427491 * 1278109427491 := rfl
  have hBridge6 : (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogY) = N3.frac (31897174063039254081225) (1633563708641371786555081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082E2LogY ^ 2) = (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogY) := pow_two q11EdgeS000G015082E2LogY
  have hBridge8 : (q11EdgeS000G015082E2LogY ^ 2) = N3.frac (31897174063039254081225) (1633563708641371786555081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1633563708641371786555081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31897174063039254081225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1633563708641371786555081 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G015082E2LogY ^ 2) * q11EdgeS000G015082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G015082E2LogY ^ 2) * q11EdgeS000G015082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G015082E2LogY ^ 2) * q11EdgeS000G015082E2LogH6)) = q11EdgeS000G015082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082E2LogY ^ 2) 5 0 q11EdgeS000G015082E2LogH6 q11EdgeS000G015082E2LogH5 q11EdgeS000G015082E2LogH6_exact hBridge32
theorem q11EdgeS000G015082E2LogH4_exact : hsum (q11EdgeS000G015082E2LogY ^ 2) 4 2 = q11EdgeS000G015082E2LogH4 := by
  have hBridge1 : q11EdgeS000G015082E2LogY = N3.frac (178597799715) (1278109427491) := rfl
  have hInt2 : (1278109427491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1278109427491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1633563708641371786555081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178597799715 : Int) * (178597799715 : Int) * (1633563708641371786555081 : Int) = (31897174063039254081225 : Int) * 1278109427491 * 1278109427491 := rfl
  have hBridge6 : (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogY) = N3.frac (31897174063039254081225) (1633563708641371786555081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082E2LogY ^ 2) = (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogY) := pow_two q11EdgeS000G015082E2LogY
  have hBridge8 : (q11EdgeS000G015082E2LogY ^ 2) = N3.frac (31897174063039254081225) (1633563708641371786555081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082E2LogH4 = N3.frac (18256275361622442938836916) (161722807155495806868953019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1633563708641371786555081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17969200795055089652105891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31897174063039254081225 : Int) * (1 : Int) * (17969200795055089652105891 : Int) = (31897174063039254081225 : Int) * 1633563708641371786555081 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G015082E2LogY ^ 2) * q11EdgeS000G015082E2LogH5) = N3.frac (31897174063039254081225) (17969200795055089652105891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17969200795055089652105891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (161722807155495806868953019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17969200795055089652105891 + (31897174063039254081225 : Int) * 9) * (161722807155495806868953019 : Int) = (18256275361622442938836916 : Int) * 9 * 17969200795055089652105891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G015082E2LogY ^ 2) * q11EdgeS000G015082E2LogH5)) = N3.frac (18256275361622442938836916) (161722807155495806868953019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (161722807155495806868953019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (161722807155495806868953019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18256275361622442938836916 : Int) * 161722807155495806868953019 = (18256275361622442938836916 : Int) * 161722807155495806868953019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G015082E2LogY ^ 2) * q11EdgeS000G015082E2LogH5)) = q11EdgeS000G015082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082E2LogY ^ 2) 4 1 q11EdgeS000G015082E2LogH5 q11EdgeS000G015082E2LogH4 q11EdgeS000G015082E2LogH5_exact hBridge32
theorem q11EdgeS000G015082E2LogH3_exact : hsum (q11EdgeS000G015082E2LogY ^ 2) 3 3 = q11EdgeS000G015082E2LogH3 := by
  have hBridge1 : q11EdgeS000G015082E2LogY = N3.frac (178597799715) (1278109427491) := rfl
  have hInt2 : (1278109427491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1278109427491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1633563708641371786555081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178597799715 : Int) * (178597799715 : Int) * (1633563708641371786555081 : Int) = (31897174063039254081225 : Int) * 1278109427491 * 1278109427491 := rfl
  have hBridge6 : (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogY) = N3.frac (31897174063039254081225) (1633563708641371786555081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082E2LogY ^ 2) = (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogY) := pow_two q11EdgeS000G015082E2LogY
  have hBridge8 : (q11EdgeS000G015082E2LogY ^ 2) = N3.frac (31897174063039254081225) (1633563708641371786555081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082E2LogH3 = N3.frac (29806752642165803373342765438164531322089010250471) (205476840044641751132805958529795533336803412575197) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082E2LogH4 = N3.frac (18256275361622442938836916) (161722807155495806868953019) := rfl
  have hInt19 : (1633563708641371786555081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (161722807155495806868953019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29353834292091678733257994075685076190971916082171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31897174063039254081225 : Int) * (18256275361622442938836916 : Int) * (29353834292091678733257994075685076190971916082171 : Int) = (64702621439160662869253051782779304445299166900 : Int) * 1633563708641371786555081 * 161722807155495806868953019 := rfl
  have hBridge23 : ((q11EdgeS000G015082E2LogY ^ 2) * q11EdgeS000G015082E2LogH4) = N3.frac (64702621439160662869253051782779304445299166900) (29353834292091678733257994075685076190971916082171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29353834292091678733257994075685076190971916082171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (205476840044641751132805958529795533336803412575197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29353834292091678733257994075685076190971916082171 + (64702621439160662869253051782779304445299166900 : Int) * 7) * (205476840044641751132805958529795533336803412575197 : Int) = (29806752642165803373342765438164531322089010250471 : Int) * 7 * 29353834292091678733257994075685076190971916082171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G015082E2LogY ^ 2) * q11EdgeS000G015082E2LogH4)) = N3.frac (29806752642165803373342765438164531322089010250471) (205476840044641751132805958529795533336803412575197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (205476840044641751132805958529795533336803412575197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (205476840044641751132805958529795533336803412575197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29806752642165803373342765438164531322089010250471 : Int) * 205476840044641751132805958529795533336803412575197 = (29806752642165803373342765438164531322089010250471 : Int) * 205476840044641751132805958529795533336803412575197 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G015082E2LogY ^ 2) * q11EdgeS000G015082E2LogH4)) = q11EdgeS000G015082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082E2LogY ^ 2) 3 2 q11EdgeS000G015082E2LogH4 q11EdgeS000G015082E2LogH3 q11EdgeS000G015082E2LogH4_exact hBridge32
theorem q11EdgeS000G015082E2LogH2_exact : hsum (q11EdgeS000G015082E2LogY ^ 2) 2 4 = q11EdgeS000G015082E2LogH2 := by
  have hBridge1 : q11EdgeS000G015082E2LogY = N3.frac (178597799715) (1278109427491) := rfl
  have hInt2 : (1278109427491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1278109427491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1633563708641371786555081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178597799715 : Int) * (178597799715 : Int) * (1633563708641371786555081 : Int) = (31897174063039254081225 : Int) * 1278109427491 * 1278109427491 := rfl
  have hBridge6 : (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogY) = N3.frac (31897174063039254081225) (1633563708641371786555081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082E2LogY ^ 2) = (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogY) := pow_two q11EdgeS000G015082E2LogY
  have hBridge8 : (q11EdgeS000G015082E2LogY ^ 2) = N3.frac (31897174063039254081225) (1633563708641371786555081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082E2LogH2 = N3.frac (340413264749640501608219270679204334067390977760948699111744758478637460832) (1678297544316174562536220957817310442968760776055591094224255671237474629785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082E2LogH3 = N3.frac (29806752642165803373342765438164531322089010250471) (205476840044641751132805958529795533336803412575197) := rfl
  have hInt19 : (1633563708641371786555081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (205476840044641751132805958529795533336803412575197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (335659508863234912507244191563462088593752155211118218844851134247494925957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31897174063039254081225 : Int) * (29806752642165803373342765438164531322089010250471 : Int) * (335659508863234912507244191563462088593752155211118218844851134247494925957 : Int) = (950751177281117820195015823148449094727764509966096053378724846228506975 : Int) * 1633563708641371786555081 * 205476840044641751132805958529795533336803412575197 := rfl
  have hBridge23 : ((q11EdgeS000G015082E2LogY ^ 2) * q11EdgeS000G015082E2LogH3) = N3.frac (950751177281117820195015823148449094727764509966096053378724846228506975) (335659508863234912507244191563462088593752155211118218844851134247494925957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (335659508863234912507244191563462088593752155211118218844851134247494925957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1678297544316174562536220957817310442968760776055591094224255671237474629785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 335659508863234912507244191563462088593752155211118218844851134247494925957 + (950751177281117820195015823148449094727764509966096053378724846228506975 : Int) * 5) * (1678297544316174562536220957817310442968760776055591094224255671237474629785 : Int) = (340413264749640501608219270679204334067390977760948699111744758478637460832 : Int) * 5 * 335659508863234912507244191563462088593752155211118218844851134247494925957 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G015082E2LogY ^ 2) * q11EdgeS000G015082E2LogH3)) = N3.frac (340413264749640501608219270679204334067390977760948699111744758478637460832) (1678297544316174562536220957817310442968760776055591094224255671237474629785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1678297544316174562536220957817310442968760776055591094224255671237474629785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1678297544316174562536220957817310442968760776055591094224255671237474629785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (340413264749640501608219270679204334067390977760948699111744758478637460832 : Int) * 1678297544316174562536220957817310442968760776055591094224255671237474629785 = (340413264749640501608219270679204334067390977760948699111744758478637460832 : Int) * 1678297544316174562536220957817310442968760776055591094224255671237474629785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G015082E2LogY ^ 2) * q11EdgeS000G015082E2LogH3)) = q11EdgeS000G015082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082E2LogY ^ 2) 2 3 q11EdgeS000G015082E2LogH3 q11EdgeS000G015082E2LogH2 q11EdgeS000G015082E2LogH3_exact hBridge32
theorem q11EdgeS000G015082E2LogH1_exact : hsum (q11EdgeS000G015082E2LogY ^ 2) 1 5 = q11EdgeS000G015082E2LogH1 := by
  have hBridge1 : q11EdgeS000G015082E2LogY = N3.frac (178597799715) (1278109427491) := rfl
  have hInt2 : (1278109427491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1278109427491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1633563708641371786555081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178597799715 : Int) * (178597799715 : Int) * (1633563708641371786555081 : Int) = (31897174063039254081225 : Int) * 1278109427491 * 1278109427491 := rfl
  have hBridge6 : (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogY) = N3.frac (31897174063039254081225) (1633563708641371786555081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082E2LogY ^ 2) = (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogY) := pow_two q11EdgeS000G015082E2LogY
  have hBridge8 : (q11EdgeS000G015082E2LogY ^ 2) = N3.frac (31897174063039254081225) (1633563708641371786555081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082E2LogH1 = N3.frac (554836124834819476108053350639028793307533955024227705866150492612360732670161630037851076447585037) (1644963576418102282272610259530529070933755104504706844691089404141242025605688303076637740591412551) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082E2LogH2 = N3.frac (340413264749640501608219270679204334067390977760948699111744758478637460832) (1678297544316174562536220957817310442968760776055591094224255671237474629785) := rfl
  have hInt19 : (1633563708641371786555081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1678297544316174562536220957817310442968760776055591094224255671237474629785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (548321192139367427424203419843509690311251701501568948230363134713747341868562767692212580197137517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31897174063039254081225 : Int) * (340413264749640501608219270679204334067390977760948699111744758478637460832 : Int) * (548321192139367427424203419843509690311251701501568948230363134713747341868562767692212580197137517 : Int) = (2171644231817349561283310265173034332094084507552919211929119299537796933866287448546165416815840 : Int) * 1633563708641371786555081 * 1678297544316174562536220957817310442968760776055591094224255671237474629785 := rfl
  have hBridge23 : ((q11EdgeS000G015082E2LogY ^ 2) * q11EdgeS000G015082E2LogH2) = N3.frac (2171644231817349561283310265173034332094084507552919211929119299537796933866287448546165416815840) (548321192139367427424203419843509690311251701501568948230363134713747341868562767692212580197137517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (548321192139367427424203419843509690311251701501568948230363134713747341868562767692212580197137517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1644963576418102282272610259530529070933755104504706844691089404141242025605688303076637740591412551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 548321192139367427424203419843509690311251701501568948230363134713747341868562767692212580197137517 + (2171644231817349561283310265173034332094084507552919211929119299537796933866287448546165416815840 : Int) * 3) * (1644963576418102282272610259530529070933755104504706844691089404141242025605688303076637740591412551 : Int) = (554836124834819476108053350639028793307533955024227705866150492612360732670161630037851076447585037 : Int) * 3 * 548321192139367427424203419843509690311251701501568948230363134713747341868562767692212580197137517 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G015082E2LogY ^ 2) * q11EdgeS000G015082E2LogH2)) = N3.frac (554836124834819476108053350639028793307533955024227705866150492612360732670161630037851076447585037) (1644963576418102282272610259530529070933755104504706844691089404141242025605688303076637740591412551) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1644963576418102282272610259530529070933755104504706844691089404141242025605688303076637740591412551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1644963576418102282272610259530529070933755104504706844691089404141242025605688303076637740591412551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (554836124834819476108053350639028793307533955024227705866150492612360732670161630037851076447585037 : Int) * 1644963576418102282272610259530529070933755104504706844691089404141242025605688303076637740591412551 = (554836124834819476108053350639028793307533955024227705866150492612360732670161630037851076447585037 : Int) * 1644963576418102282272610259530529070933755104504706844691089404141242025605688303076637740591412551 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G015082E2LogY ^ 2) * q11EdgeS000G015082E2LogH2)) = q11EdgeS000G015082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082E2LogY ^ 2) 1 4 q11EdgeS000G015082E2LogH2 q11EdgeS000G015082E2LogH1 q11EdgeS000G015082E2LogH2_exact hBridge32
theorem q11EdgeS000G015082E2LogH0_exact : hsum (q11EdgeS000G015082E2LogY ^ 2) 0 6 = q11EdgeS000G015082E2LogH0 := by
  have hBridge1 : q11EdgeS000G015082E2LogY = N3.frac (178597799715) (1278109427491) := rfl
  have hInt2 : (1278109427491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1278109427491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1633563708641371786555081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178597799715 : Int) * (178597799715 : Int) * (1633563708641371786555081 : Int) = (31897174063039254081225 : Int) * 1278109427491 * 1278109427491 := rfl
  have hBridge6 : (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogY) = N3.frac (31897174063039254081225) (1633563708641371786555081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082E2LogY ^ 2) = (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogY) := pow_two q11EdgeS000G015082E2LogY
  have hBridge8 : (q11EdgeS000G015082E2LogY ^ 2) = N3.frac (31897174063039254081225) (1633563708641371786555081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082E2LogH0 = N3.frac (901616834974616054637577843545325684491341205331134478380923682703940773235773119225834446437244478371554616100468482950652) (895717600157843250125940550957043407433173912699601740984112104379334562850525974009067653070684503762500408594302652073877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082E2LogH1 = N3.frac (554836124834819476108053350639028793307533955024227705866150492612360732670161630037851076447585037) (1644963576418102282272610259530529070933755104504706844691089404141242025605688303076637740591412551) := rfl
  have hInt19 : (1633563708641371786555081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1644963576418102282272610259530529070933755104504706844691089404141242025605688303076637740591412551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (895717600157843250125940550957043407433173912699601740984112104379334562850525974009067653070684503762500408594302652073877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31897174063039254081225 : Int) * (554836124834819476108053350639028793307533955024227705866150492612360732670161630037851076447585037 : Int) * (895717600157843250125940550957043407433173912699601740984112104379334562850525974009067653070684503762500408594302652073877 : Int) = (5899234816772804511637292588282277058167292631532737396811578324606210385247145216766793366559974609054207506165830876775 : Int) * 1633563708641371786555081 * 1644963576418102282272610259530529070933755104504706844691089404141242025605688303076637740591412551 := rfl
  have hBridge23 : ((q11EdgeS000G015082E2LogY ^ 2) * q11EdgeS000G015082E2LogH1) = N3.frac (5899234816772804511637292588282277058167292631532737396811578324606210385247145216766793366559974609054207506165830876775) (895717600157843250125940550957043407433173912699601740984112104379334562850525974009067653070684503762500408594302652073877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (895717600157843250125940550957043407433173912699601740984112104379334562850525974009067653070684503762500408594302652073877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (895717600157843250125940550957043407433173912699601740984112104379334562850525974009067653070684503762500408594302652073877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 895717600157843250125940550957043407433173912699601740984112104379334562850525974009067653070684503762500408594302652073877 + (5899234816772804511637292588282277058167292631532737396811578324606210385247145216766793366559974609054207506165830876775 : Int) * 1) * (895717600157843250125940550957043407433173912699601740984112104379334562850525974009067653070684503762500408594302652073877 : Int) = (901616834974616054637577843545325684491341205331134478380923682703940773235773119225834446437244478371554616100468482950652 : Int) * 1 * 895717600157843250125940550957043407433173912699601740984112104379334562850525974009067653070684503762500408594302652073877 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G015082E2LogY ^ 2) * q11EdgeS000G015082E2LogH1)) = N3.frac (901616834974616054637577843545325684491341205331134478380923682703940773235773119225834446437244478371554616100468482950652) (895717600157843250125940550957043407433173912699601740984112104379334562850525974009067653070684503762500408594302652073877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (895717600157843250125940550957043407433173912699601740984112104379334562850525974009067653070684503762500408594302652073877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (895717600157843250125940550957043407433173912699601740984112104379334562850525974009067653070684503762500408594302652073877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (901616834974616054637577843545325684491341205331134478380923682703940773235773119225834446437244478371554616100468482950652 : Int) * 895717600157843250125940550957043407433173912699601740984112104379334562850525974009067653070684503762500408594302652073877 = (901616834974616054637577843545325684491341205331134478380923682703940773235773119225834446437244478371554616100468482950652 : Int) * 895717600157843250125940550957043407433173912699601740984112104379334562850525974009067653070684503762500408594302652073877 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G015082E2LogY ^ 2) * q11EdgeS000G015082E2LogH1)) = q11EdgeS000G015082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082E2LogY ^ 2) 0 5 q11EdgeS000G015082E2LogH1 q11EdgeS000G015082E2LogH0 q11EdgeS000G015082E2LogH1_exact hBridge32
theorem q11EdgeS000G015082E2LogP0_exact : (q11EdgeS000G015082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G015082E2LogP0 := by
  have hBridge1 : q11EdgeS000G015082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G015082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G015082E2LogP1_exact : (q11EdgeS000G015082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G015082E2LogP1 := by
  have hBridge1 : q11EdgeS000G015082E2LogP1 = N3.frac (31897174063039254081225) (1633563708641371786555081) := rfl
  have hBridge2 : q11EdgeS000G015082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G015082E2LogY = N3.frac (178597799715) (1278109427491) := rfl
  have hInt4 : (1278109427491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1278109427491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1633563708641371786555081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178597799715 : Int) * (178597799715 : Int) * (1633563708641371786555081 : Int) = (31897174063039254081225 : Int) * 1278109427491 * 1278109427491 := rfl
  have hBridge8 : (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogY) = N3.frac (31897174063039254081225) (1633563708641371786555081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082E2LogY ^ 2) = (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogY) := pow_two q11EdgeS000G015082E2LogY
  have hBridge10 : (q11EdgeS000G015082E2LogY ^ 2) = N3.frac (31897174063039254081225) (1633563708641371786555081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1633563708641371786555081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1633563708641371786555081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31897174063039254081225 : Int) * (1633563708641371786555081 : Int) = (31897174063039254081225 : Int) * 1 * 1633563708641371786555081 := rfl
  have hBridge15 : (q11EdgeS000G015082E2LogP0 * (q11EdgeS000G015082E2LogY ^ 2)) = N3.frac (31897174063039254081225) (1633563708641371786555081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1633563708641371786555081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1633563708641371786555081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31897174063039254081225 : Int) * 1633563708641371786555081 = (31897174063039254081225 : Int) * 1633563708641371786555081 := rfl
  have hBridge19 : (q11EdgeS000G015082E2LogP0 * (q11EdgeS000G015082E2LogY ^ 2)) = q11EdgeS000G015082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082E2LogY ^ 2) 0 q11EdgeS000G015082E2LogP0 q11EdgeS000G015082E2LogP1 q11EdgeS000G015082E2LogP0_exact hBridge19
theorem q11EdgeS000G015082E2LogP2_exact : (q11EdgeS000G015082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G015082E2LogP2 := by
  have hBridge1 : q11EdgeS000G015082E2LogP2 = N3.frac (1017429713207824116492035471417242818897500625) (2668530390190152612114363097789552380997446916561) := rfl
  have hBridge2 : q11EdgeS000G015082E2LogP1 = N3.frac (31897174063039254081225) (1633563708641371786555081) := rfl
  have hBridge3 : q11EdgeS000G015082E2LogY = N3.frac (178597799715) (1278109427491) := rfl
  have hInt4 : (1278109427491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1278109427491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1633563708641371786555081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178597799715 : Int) * (178597799715 : Int) * (1633563708641371786555081 : Int) = (31897174063039254081225 : Int) * 1278109427491 * 1278109427491 := rfl
  have hBridge8 : (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogY) = N3.frac (31897174063039254081225) (1633563708641371786555081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082E2LogY ^ 2) = (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogY) := pow_two q11EdgeS000G015082E2LogY
  have hBridge10 : (q11EdgeS000G015082E2LogY ^ 2) = N3.frac (31897174063039254081225) (1633563708641371786555081) := hBridge9.trans hBridge8
  have hInt11 : (1633563708641371786555081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1633563708641371786555081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2668530390190152612114363097789552380997446916561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31897174063039254081225 : Int) * (31897174063039254081225 : Int) * (2668530390190152612114363097789552380997446916561 : Int) = (1017429713207824116492035471417242818897500625 : Int) * 1633563708641371786555081 * 1633563708641371786555081 := rfl
  have hBridge15 : (q11EdgeS000G015082E2LogP1 * (q11EdgeS000G015082E2LogY ^ 2)) = N3.frac (1017429713207824116492035471417242818897500625) (2668530390190152612114363097789552380997446916561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2668530390190152612114363097789552380997446916561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2668530390190152612114363097789552380997446916561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1017429713207824116492035471417242818897500625 : Int) * 2668530390190152612114363097789552380997446916561 = (1017429713207824116492035471417242818897500625 : Int) * 2668530390190152612114363097789552380997446916561 := rfl
  have hBridge19 : (q11EdgeS000G015082E2LogP1 * (q11EdgeS000G015082E2LogY ^ 2)) = q11EdgeS000G015082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082E2LogY ^ 2) 1 q11EdgeS000G015082E2LogP1 q11EdgeS000G015082E2LogP2 q11EdgeS000G015082E2LogP1_exact hBridge19
theorem q11EdgeS000G015082E2LogP3_exact : (q11EdgeS000G015082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G015082E2LogP3 := by
  have hBridge1 : q11EdgeS000G015082E2LogP3 = N3.frac (32453132659098074205838632768140347716370956806754839829483238265625) (4359214400821232629964210280044962189529248768975561283699365379837596441) := rfl
  have hBridge2 : q11EdgeS000G015082E2LogP2 = N3.frac (1017429713207824116492035471417242818897500625) (2668530390190152612114363097789552380997446916561) := rfl
  have hBridge3 : q11EdgeS000G015082E2LogY = N3.frac (178597799715) (1278109427491) := rfl
  have hInt4 : (1278109427491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1278109427491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1633563708641371786555081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178597799715 : Int) * (178597799715 : Int) * (1633563708641371786555081 : Int) = (31897174063039254081225 : Int) * 1278109427491 * 1278109427491 := rfl
  have hBridge8 : (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogY) = N3.frac (31897174063039254081225) (1633563708641371786555081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082E2LogY ^ 2) = (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogY) := pow_two q11EdgeS000G015082E2LogY
  have hBridge10 : (q11EdgeS000G015082E2LogY ^ 2) = N3.frac (31897174063039254081225) (1633563708641371786555081) := hBridge9.trans hBridge8
  have hInt11 : (2668530390190152612114363097789552380997446916561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1633563708641371786555081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4359214400821232629964210280044962189529248768975561283699365379837596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1017429713207824116492035471417242818897500625 : Int) * (31897174063039254081225 : Int) * (4359214400821232629964210280044962189529248768975561283699365379837596441 : Int) = (32453132659098074205838632768140347716370956806754839829483238265625 : Int) * 2668530390190152612114363097789552380997446916561 * 1633563708641371786555081 := rfl
  have hBridge15 : (q11EdgeS000G015082E2LogP2 * (q11EdgeS000G015082E2LogY ^ 2)) = N3.frac (32453132659098074205838632768140347716370956806754839829483238265625) (4359214400821232629964210280044962189529248768975561283699365379837596441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4359214400821232629964210280044962189529248768975561283699365379837596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4359214400821232629964210280044962189529248768975561283699365379837596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32453132659098074205838632768140347716370956806754839829483238265625 : Int) * 4359214400821232629964210280044962189529248768975561283699365379837596441 = (32453132659098074205838632768140347716370956806754839829483238265625 : Int) * 4359214400821232629964210280044962189529248768975561283699365379837596441 := rfl
  have hBridge19 : (q11EdgeS000G015082E2LogP2 * (q11EdgeS000G015082E2LogY ^ 2)) = q11EdgeS000G015082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082E2LogY ^ 2) 2 q11EdgeS000G015082E2LogP2 q11EdgeS000G015082E2LogP3 q11EdgeS000G015082E2LogP2_exact hBridge19
theorem q11EdgeS000G015082E2LogP4_exact : (q11EdgeS000G015082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G015082E2LogP4 := by
  have hBridge1 : q11EdgeS000G015082E2LogP4 = N3.frac (1035163221318155231437131296335425258982352491744371949009435411410871254669029871875390625) (7121054443368408148366278179785840133912359759760635691303417333944770673617698281717046496066721) := rfl
  have hBridge2 : q11EdgeS000G015082E2LogP3 = N3.frac (32453132659098074205838632768140347716370956806754839829483238265625) (4359214400821232629964210280044962189529248768975561283699365379837596441) := rfl
  have hBridge3 : q11EdgeS000G015082E2LogY = N3.frac (178597799715) (1278109427491) := rfl
  have hInt4 : (1278109427491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1278109427491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1633563708641371786555081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178597799715 : Int) * (178597799715 : Int) * (1633563708641371786555081 : Int) = (31897174063039254081225 : Int) * 1278109427491 * 1278109427491 := rfl
  have hBridge8 : (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogY) = N3.frac (31897174063039254081225) (1633563708641371786555081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082E2LogY ^ 2) = (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogY) := pow_two q11EdgeS000G015082E2LogY
  have hBridge10 : (q11EdgeS000G015082E2LogY ^ 2) = N3.frac (31897174063039254081225) (1633563708641371786555081) := hBridge9.trans hBridge8
  have hInt11 : (4359214400821232629964210280044962189529248768975561283699365379837596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1633563708641371786555081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7121054443368408148366278179785840133912359759760635691303417333944770673617698281717046496066721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32453132659098074205838632768140347716370956806754839829483238265625 : Int) * (31897174063039254081225 : Int) * (7121054443368408148366278179785840133912359759760635691303417333944770673617698281717046496066721 : Int) = (1035163221318155231437131296335425258982352491744371949009435411410871254669029871875390625 : Int) * 4359214400821232629964210280044962189529248768975561283699365379837596441 * 1633563708641371786555081 := rfl
  have hBridge15 : (q11EdgeS000G015082E2LogP3 * (q11EdgeS000G015082E2LogY ^ 2)) = N3.frac (1035163221318155231437131296335425258982352491744371949009435411410871254669029871875390625) (7121054443368408148366278179785840133912359759760635691303417333944770673617698281717046496066721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7121054443368408148366278179785840133912359759760635691303417333944770673617698281717046496066721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7121054443368408148366278179785840133912359759760635691303417333944770673617698281717046496066721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1035163221318155231437131296335425258982352491744371949009435411410871254669029871875390625 : Int) * 7121054443368408148366278179785840133912359759760635691303417333944770673617698281717046496066721 = (1035163221318155231437131296335425258982352491744371949009435411410871254669029871875390625 : Int) * 7121054443368408148366278179785840133912359759760635691303417333944770673617698281717046496066721 := rfl
  have hBridge19 : (q11EdgeS000G015082E2LogP3 * (q11EdgeS000G015082E2LogY ^ 2)) = q11EdgeS000G015082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082E2LogY ^ 2) 3 q11EdgeS000G015082E2LogP3 q11EdgeS000G015082E2LogP4 q11EdgeS000G015082E2LogP3_exact hBridge19
theorem q11EdgeS000G015082E2LogP5_exact : (q11EdgeS000G015082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G015082E2LogP5 := by
  have hBridge1 : q11EdgeS000G015082E2LogP5 = N3.frac (33018781454041624100374982117617885344274292002353012483721036465551604756592160910634718770825907301672353515625) (11632696105946016235401825337104459836794466398696126506287170186744604712344493168948930559359539009902602709016917559401) := rfl
  have hBridge2 : q11EdgeS000G015082E2LogP4 = N3.frac (1035163221318155231437131296335425258982352491744371949009435411410871254669029871875390625) (7121054443368408148366278179785840133912359759760635691303417333944770673617698281717046496066721) := rfl
  have hBridge3 : q11EdgeS000G015082E2LogY = N3.frac (178597799715) (1278109427491) := rfl
  have hInt4 : (1278109427491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1278109427491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1633563708641371786555081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178597799715 : Int) * (178597799715 : Int) * (1633563708641371786555081 : Int) = (31897174063039254081225 : Int) * 1278109427491 * 1278109427491 := rfl
  have hBridge8 : (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogY) = N3.frac (31897174063039254081225) (1633563708641371786555081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082E2LogY ^ 2) = (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogY) := pow_two q11EdgeS000G015082E2LogY
  have hBridge10 : (q11EdgeS000G015082E2LogY ^ 2) = N3.frac (31897174063039254081225) (1633563708641371786555081) := hBridge9.trans hBridge8
  have hInt11 : (7121054443368408148366278179785840133912359759760635691303417333944770673617698281717046496066721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1633563708641371786555081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11632696105946016235401825337104459836794466398696126506287170186744604712344493168948930559359539009902602709016917559401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1035163221318155231437131296335425258982352491744371949009435411410871254669029871875390625 : Int) * (31897174063039254081225 : Int) * (11632696105946016235401825337104459836794466398696126506287170186744604712344493168948930559359539009902602709016917559401 : Int) = (33018781454041624100374982117617885344274292002353012483721036465551604756592160910634718770825907301672353515625 : Int) * 7121054443368408148366278179785840133912359759760635691303417333944770673617698281717046496066721 * 1633563708641371786555081 := rfl
  have hBridge15 : (q11EdgeS000G015082E2LogP4 * (q11EdgeS000G015082E2LogY ^ 2)) = N3.frac (33018781454041624100374982117617885344274292002353012483721036465551604756592160910634718770825907301672353515625) (11632696105946016235401825337104459836794466398696126506287170186744604712344493168948930559359539009902602709016917559401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11632696105946016235401825337104459836794466398696126506287170186744604712344493168948930559359539009902602709016917559401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11632696105946016235401825337104459836794466398696126506287170186744604712344493168948930559359539009902602709016917559401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33018781454041624100374982117617885344274292002353012483721036465551604756592160910634718770825907301672353515625 : Int) * 11632696105946016235401825337104459836794466398696126506287170186744604712344493168948930559359539009902602709016917559401 = (33018781454041624100374982117617885344274292002353012483721036465551604756592160910634718770825907301672353515625 : Int) * 11632696105946016235401825337104459836794466398696126506287170186744604712344493168948930559359539009902602709016917559401 := rfl
  have hBridge19 : (q11EdgeS000G015082E2LogP4 * (q11EdgeS000G015082E2LogY ^ 2)) = q11EdgeS000G015082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082E2LogY ^ 2) 4 q11EdgeS000G015082E2LogP4 q11EdgeS000G015082E2LogP5 q11EdgeS000G015082E2LogP4_exact hBridge19
theorem q11EdgeS000G015082E2LogP6_exact : (q11EdgeS000G015082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G015082E2LogP6 := by
  have hBridge1 : q11EdgeS000G015082E2LogP6 = N3.frac (1053205819389018040706024061693137064849296667389959724912601587119629264785658852875364577482671696688280743408314782377614258056640625) (19002750192327218213254136907317997176412863448170866880563986974759556091686472999097671226548351598546892274930277141751773152519600075975866481) := rfl
  have hBridge2 : q11EdgeS000G015082E2LogP5 = N3.frac (33018781454041624100374982117617885344274292002353012483721036465551604756592160910634718770825907301672353515625) (11632696105946016235401825337104459836794466398696126506287170186744604712344493168948930559359539009902602709016917559401) := rfl
  have hBridge3 : q11EdgeS000G015082E2LogY = N3.frac (178597799715) (1278109427491) := rfl
  have hInt4 : (1278109427491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1278109427491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1633563708641371786555081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178597799715 : Int) * (178597799715 : Int) * (1633563708641371786555081 : Int) = (31897174063039254081225 : Int) * 1278109427491 * 1278109427491 := rfl
  have hBridge8 : (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogY) = N3.frac (31897174063039254081225) (1633563708641371786555081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082E2LogY ^ 2) = (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogY) := pow_two q11EdgeS000G015082E2LogY
  have hBridge10 : (q11EdgeS000G015082E2LogY ^ 2) = N3.frac (31897174063039254081225) (1633563708641371786555081) := hBridge9.trans hBridge8
  have hInt11 : (11632696105946016235401825337104459836794466398696126506287170186744604712344493168948930559359539009902602709016917559401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1633563708641371786555081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19002750192327218213254136907317997176412863448170866880563986974759556091686472999097671226548351598546892274930277141751773152519600075975866481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33018781454041624100374982117617885344274292002353012483721036465551604756592160910634718770825907301672353515625 : Int) * (31897174063039254081225 : Int) * (19002750192327218213254136907317997176412863448170866880563986974759556091686472999097671226548351598546892274930277141751773152519600075975866481 : Int) = (1053205819389018040706024061693137064849296667389959724912601587119629264785658852875364577482671696688280743408314782377614258056640625 : Int) * 11632696105946016235401825337104459836794466398696126506287170186744604712344493168948930559359539009902602709016917559401 * 1633563708641371786555081 := rfl
  have hBridge15 : (q11EdgeS000G015082E2LogP5 * (q11EdgeS000G015082E2LogY ^ 2)) = N3.frac (1053205819389018040706024061693137064849296667389959724912601587119629264785658852875364577482671696688280743408314782377614258056640625) (19002750192327218213254136907317997176412863448170866880563986974759556091686472999097671226548351598546892274930277141751773152519600075975866481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19002750192327218213254136907317997176412863448170866880563986974759556091686472999097671226548351598546892274930277141751773152519600075975866481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19002750192327218213254136907317997176412863448170866880563986974759556091686472999097671226548351598546892274930277141751773152519600075975866481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1053205819389018040706024061693137064849296667389959724912601587119629264785658852875364577482671696688280743408314782377614258056640625 : Int) * 19002750192327218213254136907317997176412863448170866880563986974759556091686472999097671226548351598546892274930277141751773152519600075975866481 = (1053205819389018040706024061693137064849296667389959724912601587119629264785658852875364577482671696688280743408314782377614258056640625 : Int) * 19002750192327218213254136907317997176412863448170866880563986974759556091686472999097671226548351598546892274930277141751773152519600075975866481 := rfl
  have hBridge19 : (q11EdgeS000G015082E2LogP5 * (q11EdgeS000G015082E2LogY ^ 2)) = q11EdgeS000G015082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082E2LogY ^ 2) 5 q11EdgeS000G015082E2LogP5 q11EdgeS000G015082E2LogP6 q11EdgeS000G015082E2LogP5_exact hBridge19
def q11EdgeS000G015082E2LogPositive : QI := ⟨((-1977063835387 : Rat) / 1099511627776), ((-988531917675 : Rat) / 549755813888)⟩
theorem q11EdgeS000G015082E2LogPositive_exact : logPos q11EdgeS000G015082E2LogArgument q11EdgeS000G015082E2LogK = q11EdgeS000G015082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G015082E2LogArgument q11EdgeS000G015082E2LogK q11EdgeS000G015082E2LogDown q11EdgeS000G015082E2LogUp q11EdgeS000G015082E2LogY q11EdgeS000G015082E2LogH0 q11EdgeS000G015082E2LogP6 q11EdgeS000G015082E2LogPositive
    q11EdgeS000G015082E2LogDown_exact q11EdgeS000G015082E2LogUp_exact q11EdgeS000G015082E2LogY_exact q11EdgeS000G015082E2LogH0_exact q11EdgeS000G015082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082E2LogDown = N3.frac (728353613603) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G015082E2LogUp = N3.frac (1456707227207) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G015082E2LogY = N3.frac (178597799715) (1278109427491) := rfl
  have hBridge7 : q11EdgeS000G015082E2LogH0 = N3.frac (901616834974616054637577843545325684491341205331134478380923682703940773235773119225834446437244478371554616100468482950652) (895717600157843250125940550957043407433173912699601740984112104379334562850525974009067653070684503762500408594302652073877) := rfl
  have hBridge8 : q11EdgeS000G015082E2LogP6 = N3.frac (1053205819389018040706024061693137064849296667389959724912601587119629264785658852875364577482671696688280743408314782377614258056640625) (19002750192327218213254136907317997176412863448170866880563986974759556091686472999097671226548351598546892274930277141751773152519600075975866481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (728353613603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 728353613602 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G015082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1278109427491 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1278109427490 rfl
  have hInt15 : (0 : Int) * 1278109427491 ≤ (178597799715 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178597799715 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G015082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1278109427491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (895717600157843250125940550957043407433173912699601740984112104379334562850525974009067653070684503762500408594302652073877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1144825109131353487651784591231607861608449763401524395432910392655234532016434509648954604108859579259374832663117738726525896306752607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (178597799715 : Int) * (901616834974616054637577843545325684491341205331134478380923682703940773235773119225834446437244478371554616100468482950652 : Int) * (1144825109131353487651784591231607861608449763401524395432910392655234532016434509648954604108859579259374832663117738726525896306752607 : Int) = (161026782912468685235185624614229682123229838241456645823607205360258623859584840020676396318546884664692560679495184435690438124664180 : Int) * 1278109427491 * 895717600157843250125940550957043407433173912699601740984112104379334562850525974009067653070684503762500408594302652073877 := rfl
  have hBridge21 : (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogH0) = N3.frac (161026782912468685235185624614229682123229838241456645823607205360258623859584840020676396318546884664692560679495184435690438124664180) (1144825109131353487651784591231607861608449763401524395432910392655234532016434509648954604108859579259374832663117738726525896306752607) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1144825109131353487651784591231607861608449763401524395432910392655234532016434509648954604108859579259374832663117738726525896306752607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1144825109131353487651784591231607861608449763401524395432910392655234532016434509648954604108859579259374832663117738726525896306752607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (161026782912468685235185624614229682123229838241456645823607205360258623859584840020676396318546884664692560679495184435690438124664180 : Int) * (1144825109131353487651784591231607861608449763401524395432910392655234532016434509648954604108859579259374832663117738726525896306752607 : Int) = (322053565824937370470371249228459364246459676482913291647214410720517247719169680041352792637093769329385121358990368871380876249328360 : Int) * 1 * 1144825109131353487651784591231607861608449763401524395432910392655234532016434509648954604108859579259374832663117738726525896306752607 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogH0)) = N3.frac (322053565824937370470371249228459364246459676482913291647214410720517247719169680041352792637093769329385121358990368871380876249328360) (1144825109131353487651784591231607861608449763401524395432910392655234532016434509648954604108859579259374832663117738726525896306752607) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1278109427491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (19002750192327218213254136907317997176412863448170866880563986974759556091686472999097671226548351598546892274930277141751773152519600075975866481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (24287594169069831011478872870699538699425799430789626819862810467502317303726699509545754330955057421648543153028387089586322636800930277261794811163566829171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (178597799715 : Int) * (1053205819389018040706024061693137064849296667389959724912601587119629264785658852875364577482671696688280743408314782377614258056640625 : Int) * (24287594169069831011478872870699538699425799430789626819862810467502317303726699509545754330955057421648543153028387089586322636800930277261794811163566829171 : Int) = (188100241989912307704536202564241697297997652861128998751857314135982671177241802210151014666855798568232792998929509968750962759928227469482421875 : Int) * 1278109427491 * 19002750192327218213254136907317997176412863448170866880563986974759556091686472999097671226548351598546892274930277141751773152519600075975866481 := rfl
  have hBridge31 : (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogP6) = N3.frac (188100241989912307704536202564241697297997652861128998751857314135982671177241802210151014666855798568232792998929509968750962759928227469482421875) (24287594169069831011478872870699538699425799430789626819862810467502317303726699509545754330955057421648543153028387089586322636800930277261794811163566829171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1278109427491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1278109427491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1633563708641371786555081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (178597799715 : Int) * (178597799715 : Int) * (1633563708641371786555081 : Int) = (31897174063039254081225 : Int) * 1278109427491 * 1278109427491 := rfl
  have hBridge36 : (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogY) = N3.frac (31897174063039254081225) (1633563708641371786555081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G015082E2LogY ^ 2) = (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogY) := pow_two q11EdgeS000G015082E2LogY
  have hBridge38 : (q11EdgeS000G015082E2LogY ^ 2) = N3.frac (31897174063039254081225) (1633563708641371786555081) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1633563708641371786555081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1633563708641371786555081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1633563708641371786555081 - (31897174063039254081225 : Int) * 1) * (1633563708641371786555081 : Int) = (1601666534578332532473856 : Int) * 1 * 1633563708641371786555081 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G015082E2LogY ^ 2)) = N3.frac (1601666534578332532473856) (1633563708641371786555081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (24287594169069831011478872870699538699425799430789626819862810467502317303726699509545754330955057421648543153028387089586322636800930277261794811163566829171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1633563708641371786555081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (23813351496632159687008309807347663768309639090366295427046923707708644120617504793303495161909314537098838600370162009359737815027536950984473727587577757696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1601666534578332532473856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (188100241989912307704536202564241697297997652861128998751857314135982671177241802210151014666855798568232792998929509968750962759928227469482421875 : Int) * 1633563708641371786555081 * (23813351496632159687008309807347663768309639090366295427046923707708644120617504793303495161909314537098838600370162009359737815027536950984473727587577757696 : Int) = (188100241989912307704536202564241697297997652861128998751857314135982671177241802210151014666855798568232792998929509968750962759928227469482421875 : Int) * 24287594169069831011478872870699538699425799430789626819862810467502317303726699509545754330955057421648543153028387089586322636800930277261794811163566829171 * (1601666534578332532473856 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogP6) / ((1 : Rat) - (q11EdgeS000G015082E2LogY ^ 2))) = N3.frac (188100241989912307704536202564241697297997652861128998751857314135982671177241802210151014666855798568232792998929509968750962759928227469482421875) (23813351496632159687008309807347663768309639090366295427046923707708644120617504793303495161909314537098838600370162009359737815027536950984473727587577757696) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23813351496632159687008309807347663768309639090366295427046923707708644120617504793303495161909314537098838600370162009359737815027536950984473727587577757696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (11906675748316079843504154903673831884154819545183147713523461853854322060308752396651747580954657268549419300185081004679868907513768475492236863793788878848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (188100241989912307704536202564241697297997652861128998751857314135982671177241802210151014666855798568232792998929509968750962759928227469482421875 : Int) * (11906675748316079843504154903673831884154819545183147713523461853854322060308752396651747580954657268549419300185081004679868907513768475492236863793788878848 : Int) = (188100241989912307704536202564241697297997652861128998751857314135982671177241802210151014666855798568232792998929509968750962759928227469482421875 : Int) * 1 * 23813351496632159687008309807347663768309639090366295427046923707708644120617504793303495161909314537098838600370162009359737815027536950984473727587577757696 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogP6) / ((1 : Rat) - (q11EdgeS000G015082E2LogY ^ 2)))) = N3.frac (188100241989912307704536202564241697297997652861128998751857314135982671177241802210151014666855798568232792998929509968750962759928227469482421875) (11906675748316079843504154903673831884154819545183147713523461853854322060308752396651747580954657268549419300185081004679868907513768475492236863793788878848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge60 : (q11EdgeS000G015082E2LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeS000G015082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS000G015082E2LogK : Rat) = N3.frac (-3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-3 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hBridge65 : (q11EdgeS000G015082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1456707227207 : Int) * 549755813888 - (728353613603 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G015082E2LogUp - q11EdgeS000G015082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1456707227206 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (728353613603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1456707227206 : Int) = (1 : Int) * 1099511627776 * (728353613603 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G015082E2LogUp - q11EdgeS000G015082E2LogDown) / q11EdgeS000G015082E2LogDown) = N3.frac (1) (1456707227206) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1144825109131353487651784591231607861608449763401524395432910392655234532016434509648954604108859579259374832663117738726525896306752607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (11906675748316079843504154903673831884154819545183147713523461853854322060308752396651747580954657268549419300185081004679868907513768475492236863793788878848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1700953678330868549072022129096261697736402792169021101931923121979188865758393199521678225850665324078488471455011572097124129644824067927462409113398411264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((322053565824937370470371249228459364246459676482913291647214410720517247719169680041352792637093769329385121358990368871380876249328360 : Int) * 11906675748316079843504154903673831884154819545183147713523461853854322060308752396651747580954657268549419300185081004679868907513768475492236863793788878848 - (188100241989912307704536202564241697297997652861128998751857314135982671177241802210151014666855798568232792998929509968750962759928227469482421875 : Int) * 1144825109131353487651784591231607861608449763401524395432910392655234532016434509648954604108859579259374832663117738726525896306752607) * (1700953678330868549072022129096261697736402792169021101931923121979188865758393199521678225850665324078488471455011572097124129644824067927462409113398411264 : Int) = (478499460755524031519182454315019913789873431982767663038168539257952317337947765730897322305261349047173139465904979708523425213954035856813620782846907595 : Int) * 1144825109131353487651784591231607861608449763401524395432910392655234532016434509648954604108859579259374832663117738726525896306752607 * 11906675748316079843504154903673831884154819545183147713523461853854322060308752396651747580954657268549419300185081004679868907513768475492236863793788878848 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogP6) / ((1 : Rat) - (q11EdgeS000G015082E2LogY ^ 2))))) = N3.frac (478499460755524031519182454315019913789873431982767663038168539257952317337947765730897322305261349047173139465904979708523425213954035856813620782846907595) (1700953678330868549072022129096261697736402792169021101931923121979188865758393199521678225850665324078488471455011572097124129644824067927462409113398411264) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G015082E2LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1700953678330868549072022129096261697736402792169021101931923121979188865758393199521678225850665324078488471455011572097124129644824067927462409113398411264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (811077918210443758522044243381625031345559497913847495046578942288965638045498466263617623257954275168651805617814813660203995535289796794635014111232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((478499460755524031519182454315019913789873431982767663038168539257952317337947765730897322305261349047173139465904979708523425213954035856813620782846907595 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 1700953678330868549072022129096261697736402792169021101931923121979188865758393199521678225850665324078488471455011572097124129644824067927462409113398411264) * (811077918210443758522044243381625031345559497913847495046578942288965638045498466263617623257954275168651805617814813660203995535289796794635014111232000000000000000000000 : Int) = (-1458422793597605225971555284118387109148681018525990329954973057507699039435775306219682858968798319719767690632642623467830825195275752424768589491595022825747602412314553 : Int) * 1700953678330868549072022129096261697736402792169021101931923121979188865758393199521678225850665324078488471455011572097124129644824067927462409113398411264 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogP6) / ((1 : Rat) - (q11EdgeS000G015082E2LogY ^ 2))))) + ((q11EdgeS000G015082E2LogK : Rat) * L2.hi)) = N3.frac (-1458422793597605225971555284118387109148681018525990329954973057507699039435775306219682858968798319719767690632642623467830825195275752424768589491595022825747602412314553) (811077918210443758522044243381625031345559497913847495046578942288965638045498466263617623257954275168651805617814813660203995535289796794635014111232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1144825109131353487651784591231607861608449763401524395432910392655234532016434509648954604108859579259374832663117738726525896306752607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (11906675748316079843504154903673831884154819545183147713523461853854322060308752396651747580954657268549419300185081004679868907513768475492236863793788878848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (11906675748316079843504154903673831884154819545183147713523461853854322060308752396651747580954657268549419300185081004679868907513768475492236863793788878848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((322053565824937370470371249228459364246459676482913291647214410720517247719169680041352792637093769329385121358990368871380876249328360 : Int) * 11906675748316079843504154903673831884154819545183147713523461853854322060308752396651747580954657268549419300185081004679868907513768475492236863793788878848 + (188100241989912307704536202564241697297997652861128998751857314135982671177241802210151014666855798568232792998929509968750962759928227469482421875 : Int) * 1144825109131353487651784591231607861608449763401524395432910392655234532016434509648954604108859579259374832663117738726525896306752607) * (11906675748316079843504154903673831884154819545183147713523461853854322060308752396651747580954657268549419300185081004679868907513768475492236863793788878848 : Int) = (3349496225664868704614101795614211801657597418475368946989437772309380849637599702470764860557131472663923573397800443957522996435180176517551800418893196915 : Int) * 1144825109131353487651784591231607861608449763401524395432910392655234532016434509648954604108859579259374832663117738726525896306752607 * 11906675748316079843504154903673831884154819545183147713523461853854322060308752396651747580954657268549419300185081004679868907513768475492236863793788878848 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogP6) / ((1 : Rat) - (q11EdgeS000G015082E2LogY ^ 2))))) = N3.frac (3349496225664868704614101795614211801657597418475368946989437772309380849637599702470764860557131472663923573397800443957522996435180176517551800418893196915) (11906675748316079843504154903673831884154819545183147713523461853854322060308752396651747580954657268549419300185081004679868907513768475492236863793788878848) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (11906675748316079843504154903673831884154819545183147713523461853854322060308752396651747580954657268549419300185081004679868907513768475492236863793788878848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1456707227206 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (11906675748316079843504154903673831884154819545183147713523461853854322060308752396651747580954657268549419300185081004679868907513768475492236863793788878848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((3349496225664868704614101795614211801657597418475368946989437772309380849637599702470764860557131472663923573397800443957522996435180176517551800418893196915 : Int) * 1456707227206 + (1 : Int) * 11906675748316079843504154903673831884154819545183147713523461853854322060308752396651747580954657268549419300185081004679868907513768475492236863793788878848) * (11906675748316079843504154903673831884154819545183147713523461853854322060308752396651747580954657268549419300185081004679868907513768475492236863793788878848 : Int) = (3349496225673042396297607323631134323682119366115231447878486682430823795131297781919235220916143306787952546475037364157325283434831752891302806558783467123 : Int) * 11906675748316079843504154903673831884154819545183147713523461853854322060308752396651747580954657268549419300185081004679868907513768475492236863793788878848 * 1456707227206 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogP6) / ((1 : Rat) - (q11EdgeS000G015082E2LogY ^ 2))))) + ((q11EdgeS000G015082E2LogUp - q11EdgeS000G015082E2LogDown) / q11EdgeS000G015082E2LogDown)) = N3.frac (3349496225673042396297607323631134323682119366115231447878486682430823795131297781919235220916143306787952546475037364157325283434831752891302806558783467123) (11906675748316079843504154903673831884154819545183147713523461853854322060308752396651747580954657268549419300185081004679868907513768475492236863793788878848) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G015082E2LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (11906675748316079843504154903673831884154819545183147713523461853854322060308752396651747580954657268549419300185081004679868907513768475492236863793788878848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (5677545427473106309654309703671375219418916485396932465326052596022759466318489263845323362805679926180562639324703695621427968747028577562445098778624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((3349496225673042396297607323631134323682119366115231447878486682430823795131297781919235220916143306787952546475037364157325283434831752891302806558783467123 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 11906675748316079843504154903673831884154819545183147713523461853854322060308752396651747580954657268549419300185081004679868907513768475492236863793788878848) * (5677545427473106309654309703671375219418916485396932465326052596022759466318489263845323362805679926180562639324703695621427968747028577562445098778624000000000000000000000 : Int) = (-10208959554999952692173883237707692705342342882442400171688246839632032096266494549541485547258707626309850669223226415458845563031078242462211137354348172082404585203147249 : Int) * 11906675748316079843504154903673831884154819545183147713523461853854322060308752396651747580954657268549419300185081004679868907513768475492236863793788878848 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogP6) / ((1 : Rat) - (q11EdgeS000G015082E2LogY ^ 2))))) + ((q11EdgeS000G015082E2LogUp - q11EdgeS000G015082E2LogDown) / q11EdgeS000G015082E2LogDown)) + ((q11EdgeS000G015082E2LogK : Rat) * L2.lo)) = N3.frac (-10208959554999952692173883237707692705342342882442400171688246839632032096266494549541485547258707626309850669223226415458845563031078242462211137354348172082404585203147249) (5677545427473106309654309703671375219418916485396932465326052596022759466318489263845323362805679926180562639324703695621427968747028577562445098778624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (811077918210443758522044243381625031345559497913847495046578942288965638045498466263617623257954275168651805617814813660203995535289796794635014111232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1977063835387 : Int) * 811077918210443758522044243381625031345559497913847495046578942288965638045498466263617623257954275168651805617814813660203995535289796794635014111232000000000000000000000 ≤ (-1458422793597605225971555284118387109148681018525990329954973057507699039435775306219682858968798319719767690632642623467830825195275752424768589491595022825747602412314553 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 719235479419396892398103720974710014052114003364088608578304700943880571185528340707412410672861392630470419353902599574914145588468971536033138049162467506761523236175872 rfl
  have hInt114 : (-1458422793597605225971555284118387109148681018525990329954973057507699039435775306219682858968798319719767690632642623467830825195275752424768589491595022825747602412314553 : Int) * 1099511627776 < ((-1977063835387 : Int)+1) * 811077918210443758522044243381625031345559497913847495046578942288965638045498466263617623257954275168651805617814813660203995535289796794635014111232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91842438791046866123940522406915017293445494549758886468274241345085066859970125556205212585092882538181386263912214085289849946820825258601876062069532493238476763824127 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogP6) / ((1 : Rat) - (q11EdgeS000G015082E2LogY ^ 2))))) + ((q11EdgeS000G015082E2LogK : Rat) * L2.hi))) = N3.frac (-1977063835387) 1099511627776 := root129_rdn_cert (-1977063835387 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (5677545427473106309654309703671375219418916485396932465326052596022759466318489263845323362805679926180562639324703695621427968747028577562445098778624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1977063835350 : Int)-1) * 5677545427473106309654309703671375219418916485396932465326052596022759466318489263845323362805679926180562639324703695621427968747028577562445098778624000000000000000000000 < (-10208959554999952692173883237707692705342342882442400171688246839632032096266494549541485547258707626309850669223226415458845563031078242462211137354348172082404585203147249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2165780795807566979959027688821646167849260174527213582403799929523333606360937585802618187844694789285363539187150284285634594366719891962734336562198915081484613793611775 rfl
  have hInt118 : (-10208959554999952692173883237707692705342342882442400171688246839632032096266494549541485547258707626309850669223226415458845563031078242462211137354348172082404585203147249 : Int) * 1099511627776 ≤ (-1977063835350 : Int) * 5677545427473106309654309703671375219418916485396932465326052596022759466318489263845323362805679926180562639324703695621427968747028577562445098778624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3511764631665539329695282014849729051569656310869718882922252666499425859957551678042705174960985136895199100137553411335793374380308685599710762216425084918515386206388224 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogP6) / ((1 : Rat) - (q11EdgeS000G015082E2LogY ^ 2))))) + ((q11EdgeS000G015082E2LogUp - q11EdgeS000G015082E2LogDown) / q11EdgeS000G015082E2LogDown)) + ((q11EdgeS000G015082E2LogK : Rat) * L2.lo))) = N3.frac (-1977063835350) 1099511627776 := root129_rup_cert (-1977063835350 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G015082E2LogPositive.lo = N3.frac (-1977063835387) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G015082E2LogPositive.hi = N3.frac (-988531917675) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1977063835387 : Int) * 1099511627776 = (-1977063835387 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogP6) / ((1 : Rat) - (q11EdgeS000G015082E2LogY ^ 2))))) + ((q11EdgeS000G015082E2LogK : Rat) * L2.hi))) = q11EdgeS000G015082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1977063835350 : Int) * 549755813888 = (-988531917675 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G015082E2LogY * q11EdgeS000G015082E2LogP6) / ((1 : Rat) - (q11EdgeS000G015082E2LogY ^ 2))))) + ((q11EdgeS000G015082E2LogUp - q11EdgeS000G015082E2LogDown) / q11EdgeS000G015082E2LogDown)) + ((q11EdgeS000G015082E2LogK : Rat) * L2.lo))) = q11EdgeS000G015082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G015082E2LogValue : QI := ⟨((-1977063835387 : Rat) / 1099511627776), ((-988531917675 : Rat) / 549755813888)⟩
theorem q11EdgeS000G015082E2LogValue_exact : logI q11EdgeS000G015082E2LogArgument = q11EdgeS000G015082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G015082E2LogArgument q11EdgeS000G015082E2LogK q11EdgeS000G015082E2LogPositive q11EdgeS000G015082E2LogValue q11EdgeS000G015082E2LogK_exact q11EdgeS000G015082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082E2LogArgument = N3.frac (4141381442609348377623151740022251410722241) (25007067809707036093241710360074456025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25007067809707036093241710360074456025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25007067809707036093241710360074456024999999 rfl
  have hInt7 : (0 : Int) * 25007067809707036093241710360074456025000000 < (4141381442609348377623151740022251410722241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4141381442609348377623151740022251410722240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G015082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G015082E2LogPositive.lo = N3.frac (-1977063835387) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G015082E2LogPositive.hi = N3.frac (-988531917675) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G015082E2LogValue.lo = N3.frac (-1977063835387) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G015082E2LogValue.hi = N3.frac (-988531917675) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1977063835387 : Int) * 1099511627776 = (-1977063835387 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G015082E2LogPositive.lo = q11EdgeS000G015082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-988531917675 : Int) * 549755813888 = (-988531917675 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G015082E2LogPositive.hi = q11EdgeS000G015082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G015082E2AtanMagnitude : Rat := ((2030480386952561583329 : Rat) / 136128030950000000000)
def q11EdgeS000G015082E2AtanReduced : Rat := ((136128030950000000000 : Rat) / 2030480386952561583329)
def q11EdgeS000G015082E2AtanRatio : Rat := ((136128030950000000000 : Rat) / 2030480386952561583329)
def q11EdgeS000G015082E2AtanDown : Rat := ((1151777569 : Rat) / 17179869184)
def q11EdgeS000G015082E2AtanUp : Rat := ((73713764417 : Rat) / 1099511627776)
def q11EdgeS000G015082E2AtanIndex : Nat := 0
theorem q11EdgeS000G015082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G015082E2AtanArgument = q11EdgeS000G015082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G015082E2AtanArgument = N3.frac (2030480386952561583329) (136128030950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt5 : (0 : Int) * 136128030950000000000 ≤ (2030480386952561583329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2030480386952561583329 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G015082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G015082E2AtanMagnitude = N3.frac (2030480386952561583329) (136128030950000000000) := rfl
  have hInt8 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2030480386952561583329 : Int) * 136128030950000000000 = (2030480386952561583329 : Int) * 136128030950000000000 := rfl
  have hBridge11 : q11EdgeS000G015082E2AtanArgument = q11EdgeS000G015082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G015082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G015082E2AtanMagnitude = q11EdgeS000G015082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G015082E2AtanMagnitude = N3.frac (2030480386952561583329) (136128030950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt5 : (1 : Int) * 136128030950000000000 < (2030480386952561583329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1894352356002561583328 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G015082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2030480386952561583329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2030480386952561583329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 136128030950000000000 * (2030480386952561583329 : Int) = (136128030950000000000 : Int) * 1 * (2030480386952561583329 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G015082E2AtanMagnitude) = N3.frac (136128030950000000000) (2030480386952561583329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G015082E2AtanReduced = N3.frac (136128030950000000000) (2030480386952561583329) := rfl
  have hInt14 : (2030480386952561583329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2030480386952561583329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (136128030950000000000 : Int) * 2030480386952561583329 = (136128030950000000000 : Int) * 2030480386952561583329 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G015082E2AtanMagnitude) = q11EdgeS000G015082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G015082E2AtanIndex_exact : atIdx q11EdgeS000G015082E2AtanReduced = q11EdgeS000G015082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G015082E2AtanReduced = N3.frac (136128030950000000000) (2030480386952561583329) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2030480386952561583329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2030480386952561583328 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (136128030950000000000 : Int) * 8 < (1 : Int) * 2030480386952561583329 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 941456139352561583328 rfl
  have hBridge13 : q11EdgeS000G015082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G015082E2AtanIndex]
theorem q11EdgeS000G015082E2AtanRatio_exact : (q11EdgeS000G015082E2AtanReduced - (q11EdgeS000G015082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G015082E2AtanReduced * ((q11EdgeS000G015082E2AtanIndex : Rat) / 4)) = q11EdgeS000G015082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G015082E2AtanReduced = N3.frac (136128030950000000000) (2030480386952561583329) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G015082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G015082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G015082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G015082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2030480386952561583329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2030480386952561583329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((136128030950000000000 : Int) * 1 - (0 : Int) * 2030480386952561583329) * (2030480386952561583329 : Int) = (136128030950000000000 : Int) * 2030480386952561583329 * 1 := rfl
  have hBridge16 : (q11EdgeS000G015082E2AtanReduced - ((q11EdgeS000G015082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (136128030950000000000) (2030480386952561583329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2030480386952561583329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (136128030950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2030480386952561583329 * 1 := rfl
  have hBridge22 : (q11EdgeS000G015082E2AtanReduced * ((q11EdgeS000G015082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G015082E2AtanReduced * ((q11EdgeS000G015082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2030480386952561583329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2030480386952561583329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (136128030950000000000 : Int) * 1 * (2030480386952561583329 : Int) = (136128030950000000000 : Int) * 2030480386952561583329 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G015082E2AtanReduced - ((q11EdgeS000G015082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G015082E2AtanReduced * ((q11EdgeS000G015082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (136128030950000000000) (2030480386952561583329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G015082E2AtanRatio = N3.frac (136128030950000000000) (2030480386952561583329) := rfl
  have hInt35 : (2030480386952561583329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2030480386952561583329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (136128030950000000000 : Int) * 2030480386952561583329 = (136128030950000000000 : Int) * 2030480386952561583329 := rfl
  have hBridge38 : ((q11EdgeS000G015082E2AtanReduced - ((q11EdgeS000G015082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G015082E2AtanReduced * ((q11EdgeS000G015082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G015082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G015082E2AtanDown_exact : rdn q11EdgeS000G015082E2AtanRatio = q11EdgeS000G015082E2AtanDown := by
  have hBridge1 : q11EdgeS000G015082E2AtanRatio = N3.frac (136128030950000000000) (2030480386952561583329) := rfl
  have hInt2 : 0 < (2030480386952561583329 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (73713764416 : Int) * 2030480386952561583329 ≤ (136128030950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 646562945954140979136 rfl
  have hInt4 : (136128030950000000000 : Int) * 1099511627776 < ((73713764416 : Int)+1) * 2030480386952561583329 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1383917440998420604192 rfl
  have hBridge5 : (rdn q11EdgeS000G015082E2AtanRatio) = N3.frac (73713764416) 1099511627776 := root129_rdn_cert (73713764416 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G015082E2AtanDown = N3.frac (1151777569) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73713764416 : Int) * 17179869184 = (1151777569 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G015082E2AtanRatio) = q11EdgeS000G015082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G015082E2AtanUp_exact : rup q11EdgeS000G015082E2AtanRatio = q11EdgeS000G015082E2AtanUp := by
  have hBridge1 : q11EdgeS000G015082E2AtanRatio = N3.frac (136128030950000000000) (2030480386952561583329) := rfl
  have hInt2 : 0 < (2030480386952561583329 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((73713764417 : Int)-1) * 2030480386952561583329 < (136128030950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646562945954140979135 rfl
  have hInt4 : (136128030950000000000 : Int) * 1099511627776 ≤ (73713764417 : Int) * 2030480386952561583329 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1383917440998420604193 rfl
  have hBridge5 : (rup q11EdgeS000G015082E2AtanRatio) = N3.frac (73713764417) 1099511627776 := root129_rup_cert (73713764417 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G015082E2AtanUp = N3.frac (73713764417) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73713764417 : Int) * 1099511627776 = (73713764417 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G015082E2AtanRatio) = q11EdgeS000G015082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G015082E2AtanH0 : Rat := ((7749119510274310040641739339478844849212534411379389685292617832276623404103400293226202585648036746870533 : Rat) / (3465 * 2 ^ 340))
def q11EdgeS000G015082E2AtanH1 : Rat := ((8741214438229005575411667293191907756883099428773350596061198225628091686846447408187 : Rat) / (3465 * 2 ^ 272))
def q11EdgeS000G015082E2AtanH2 : Rat := ((17760724874082461530970654515658689947581364321634254499603015813 : Rat) / (3465 * 2 ^ 204))
def q11EdgeS000G015082E2AtanH3 : Rat := ((8594078541862007927470269183404678818667455 : Rat) / (693 * 2 ^ 136))
def q11EdgeS000G015082E2AtanH4 : Rat := ((3234687632856817136567 : Rat) / (99 * 2 ^ 68))
def q11EdgeS000G015082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G015082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G015082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G015082E2AtanP1 : Rat := ((1326591568451549761 : Rat) / (1 * 2 ^ 68))
def q11EdgeS000G015082E2AtanP2 : Rat := ((1759845189486742835153927682659157121 : Rat) / (1 * 2 ^ 136))
def q11EdgeS000G015082E2AtanP3 : Rat := ((2334595790153132967609352885779636098021781970448998081 : Rat) / (1 * 2 ^ 204))
def q11EdgeS000G015082E2AtanP4 : Rat := ((3097055090959629794688638001136956390682572421060774249853135154165008641 : Rat) / (1 * 2 ^ 272))
def q11EdgeS000G015082E2AtanP5 : Rat := ((4108527170696992400162172452152794319892124724808706939001878312875818007761646894406484801 : Rat) / (1 * 2 ^ 340))
def q11EdgeS000G015082E2AtanP6 : Rat := ((5450337503400731263005452929299825724417565540164997503532544495048465730929318167997296901662398416741682561 : Rat) / (1 * 2 ^ 408))
theorem q11EdgeS000G015082E2AtanH6_exact : hsum (-q11EdgeS000G015082E2AtanDown ^ 2) 6 0 = q11EdgeS000G015082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G015082E2AtanDown = N3.frac (1151777569) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1151777569 : Int) * (1151777569 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1326591568451549761 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanDown) = N3.frac (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082E2AtanDown ^ 2) = (q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanDown) := pow_two q11EdgeS000G015082E2AtanDown
  have hBridge8 : (q11EdgeS000G015082E2AtanDown ^ 2) = N3.frac (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082E2AtanDown ^ 2)) = N3.frac (-1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G015082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G015082E2AtanH5_exact : hsum (-q11EdgeS000G015082E2AtanDown ^ 2) 5 1 = q11EdgeS000G015082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G015082E2AtanDown = N3.frac (1151777569) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1151777569 : Int) * (1151777569 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1326591568451549761 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanDown) = N3.frac (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082E2AtanDown ^ 2) = (q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanDown) := pow_two q11EdgeS000G015082E2AtanDown
  have hBridge8 : (q11EdgeS000G015082E2AtanDown ^ 2) = N3.frac (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082E2AtanDown ^ 2)) = N3.frac (-1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1326591568451549761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G015082E2AtanDown ^ 2)) * q11EdgeS000G015082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G015082E2AtanDown ^ 2)) * q11EdgeS000G015082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G015082E2AtanDown ^ 2)) * q11EdgeS000G015082E2AtanH6)) = q11EdgeS000G015082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082E2AtanDown ^ 2) 5 0 q11EdgeS000G015082E2AtanH6 q11EdgeS000G015082E2AtanH5 q11EdgeS000G015082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_67d6ff68840aef0e : q11EdgeS000G015082E2AtanH4 = N3.frac (3234687632856817136567) (((99 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS000G015082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082E2AtanH4_exact : hsum (-q11EdgeS000G015082E2AtanDown ^ 2) 4 2 = q11EdgeS000G015082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G015082E2AtanDown = N3.frac (1151777569) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1151777569 : Int) * (1151777569 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1326591568451549761 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanDown) = N3.frac (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082E2AtanDown ^ 2) = (q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanDown) := pow_two q11EdgeS000G015082E2AtanDown
  have hBridge8 : (q11EdgeS000G015082E2AtanDown ^ 2) = N3.frac (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082E2AtanDown ^ 2)) = N3.frac (-1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082E2AtanH4 = N3.frac (3234687632856817136567) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_67d6ff68840aef0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1326591568451549761 : Int) * (1 : Int) * (((11 * 2 ^ 68 : Nat) : Int) : Int) = (-1326591568451549761 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G015082E2AtanDown ^ 2)) * q11EdgeS000G015082E2AtanH5) = N3.frac (-1326591568451549761) (((11 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 68 : Nat) : Int) + (-1326591568451549761 : Int) * 9) * (((99 * 2 ^ 68 : Nat) : Int) : Int) = (3234687632856817136567 : Int) * 9 * ((11 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G015082E2AtanDown ^ 2)) * q11EdgeS000G015082E2AtanH5)) = N3.frac (3234687632856817136567) (((99 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3234687632856817136567 : Int) * ((99 * 2 ^ 68 : Nat) : Int) = (3234687632856817136567 : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G015082E2AtanDown ^ 2)) * q11EdgeS000G015082E2AtanH5)) = q11EdgeS000G015082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082E2AtanDown ^ 2) 4 1 q11EdgeS000G015082E2AtanH5 q11EdgeS000G015082E2AtanH4 q11EdgeS000G015082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f532979c7a6b60d2 : q11EdgeS000G015082E2AtanH3 = N3.frac (8594078541862007927470269183404678818667455) (((693 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS000G015082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082E2AtanH3_exact : hsum (-q11EdgeS000G015082E2AtanDown ^ 2) 3 3 = q11EdgeS000G015082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G015082E2AtanDown = N3.frac (1151777569) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1151777569 : Int) * (1151777569 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1326591568451549761 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanDown) = N3.frac (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082E2AtanDown ^ 2) = (q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanDown) := pow_two q11EdgeS000G015082E2AtanDown
  have hBridge8 : (q11EdgeS000G015082E2AtanDown ^ 2) = N3.frac (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082E2AtanDown ^ 2)) = N3.frac (-1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082E2AtanH3 = N3.frac (8594078541862007927470269183404678818667455) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_f532979c7a6b60d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082E2AtanH4 = N3.frac (3234687632856817136567) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_67d6ff68840aef0e
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1326591568451549761 : Int) * (3234687632856817136567 : Int) * (((99 * 2 ^ 136 : Nat) : Int) : Int) = (-4291109340322355792213838192293533210487 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082E2AtanDown ^ 2)) * q11EdgeS000G015082E2AtanH4) = N3.frac (-4291109340322355792213838192293533210487) (((99 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 136 : Nat) : Int) + (-4291109340322355792213838192293533210487 : Int) * 7) * (((693 * 2 ^ 136 : Nat) : Int) : Int) = (8594078541862007927470269183404678818667455 : Int) * 7 * ((99 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G015082E2AtanDown ^ 2)) * q11EdgeS000G015082E2AtanH4)) = N3.frac (8594078541862007927470269183404678818667455) (((693 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8594078541862007927470269183404678818667455 : Int) * ((693 * 2 ^ 136 : Nat) : Int) = (8594078541862007927470269183404678818667455 : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G015082E2AtanDown ^ 2)) * q11EdgeS000G015082E2AtanH4)) = q11EdgeS000G015082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082E2AtanDown ^ 2) 3 2 q11EdgeS000G015082E2AtanH4 q11EdgeS000G015082E2AtanH3 q11EdgeS000G015082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0a73263fc5d7778d : q11EdgeS000G015082E2AtanH2 = N3.frac (17760724874082461530970654515658689947581364321634254499603015813) (((3465 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS000G015082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082E2AtanH2_exact : hsum (-q11EdgeS000G015082E2AtanDown ^ 2) 2 4 = q11EdgeS000G015082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G015082E2AtanDown = N3.frac (1151777569) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1151777569 : Int) * (1151777569 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1326591568451549761 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanDown) = N3.frac (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082E2AtanDown ^ 2) = (q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanDown) := pow_two q11EdgeS000G015082E2AtanDown
  have hBridge8 : (q11EdgeS000G015082E2AtanDown ^ 2) = N3.frac (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082E2AtanDown ^ 2)) = N3.frac (-1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082E2AtanH2 = N3.frac (17760724874082461530970654515658689947581364321634254499603015813) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_0a73263fc5d7778d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082E2AtanH3 = N3.frac (8594078541862007927470269183404678818667455) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_f532979c7a6b60d2
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1326591568451549761 : Int) * (8594078541862007927470269183404678818667455 : Int) * (((693 * 2 ^ 204 : Nat) : Int) : Int) = (-11400832132244528847724232844024197836964494685870491643728255 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082E2AtanDown ^ 2)) * q11EdgeS000G015082E2AtanH3) = N3.frac (-11400832132244528847724232844024197836964494685870491643728255) (((693 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 204 : Nat) : Int) + (-11400832132244528847724232844024197836964494685870491643728255 : Int) * 5) * (((3465 * 2 ^ 204 : Nat) : Int) : Int) = (17760724874082461530970654515658689947581364321634254499603015813 : Int) * 5 * ((693 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G015082E2AtanDown ^ 2)) * q11EdgeS000G015082E2AtanH3)) = N3.frac (17760724874082461530970654515658689947581364321634254499603015813) (((3465 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (17760724874082461530970654515658689947581364321634254499603015813 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) = (17760724874082461530970654515658689947581364321634254499603015813 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G015082E2AtanDown ^ 2)) * q11EdgeS000G015082E2AtanH3)) = q11EdgeS000G015082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082E2AtanDown ^ 2) 2 3 q11EdgeS000G015082E2AtanH3 q11EdgeS000G015082E2AtanH2 q11EdgeS000G015082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dee8961a15e388d4 : q11EdgeS000G015082E2AtanH1 = N3.frac (8741214438229005575411667293191907756883099428773350596061198225628091686846447408187) (((3465 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS000G015082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082E2AtanH1_exact : hsum (-q11EdgeS000G015082E2AtanDown ^ 2) 1 5 = q11EdgeS000G015082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G015082E2AtanDown = N3.frac (1151777569) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1151777569 : Int) * (1151777569 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1326591568451549761 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanDown) = N3.frac (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082E2AtanDown ^ 2) = (q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanDown) := pow_two q11EdgeS000G015082E2AtanDown
  have hBridge8 : (q11EdgeS000G015082E2AtanDown ^ 2) = N3.frac (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082E2AtanDown ^ 2)) = N3.frac (-1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082E2AtanH1 = N3.frac (8741214438229005575411667293191907756883099428773350596061198225628091686846447408187) (((3465 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_dee8961a15e388d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082E2AtanH2 = N3.frac (17760724874082461530970654515658689947581364321634254499603015813) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_0a73263fc5d7778d
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1326591568451549761 : Int) * (17760724874082461530970654515658689947581364321634254499603015813 : Int) * (((3465 * 2 ^ 272 : Nat) : Int) : Int) = (-23561227867545506275748731734515435194947052106419509586627294873605381169239370693 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082E2AtanDown ^ 2)) * q11EdgeS000G015082E2AtanH2) = N3.frac (-23561227867545506275748731734515435194947052106419509586627294873605381169239370693) (((3465 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) + (-23561227867545506275748731734515435194947052106419509586627294873605381169239370693 : Int) * 3) * (((3465 * 2 ^ 272 : Nat) : Int) : Int) = (8741214438229005575411667293191907756883099428773350596061198225628091686846447408187 : Int) * 3 * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G015082E2AtanDown ^ 2)) * q11EdgeS000G015082E2AtanH2)) = N3.frac (8741214438229005575411667293191907756883099428773350596061198225628091686846447408187) (((3465 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8741214438229005575411667293191907756883099428773350596061198225628091686846447408187 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) = (8741214438229005575411667293191907756883099428773350596061198225628091686846447408187 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G015082E2AtanDown ^ 2)) * q11EdgeS000G015082E2AtanH2)) = q11EdgeS000G015082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082E2AtanDown ^ 2) 1 4 q11EdgeS000G015082E2AtanH2 q11EdgeS000G015082E2AtanH1 q11EdgeS000G015082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_73cc1160d3a11bad : q11EdgeS000G015082E2AtanH0 = N3.frac (7749119510274310040641739339478844849212534411379389685292617832276623404103400293226202585648036746870533) (((3465 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS000G015082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082E2AtanH0_exact : hsum (-q11EdgeS000G015082E2AtanDown ^ 2) 0 6 = q11EdgeS000G015082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G015082E2AtanDown = N3.frac (1151777569) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1151777569 : Int) * (1151777569 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1326591568451549761 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanDown) = N3.frac (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082E2AtanDown ^ 2) = (q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanDown) := pow_two q11EdgeS000G015082E2AtanDown
  have hBridge8 : (q11EdgeS000G015082E2AtanDown ^ 2) = N3.frac (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082E2AtanDown ^ 2)) = N3.frac (-1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082E2AtanH0 = N3.frac (7749119510274310040641739339478844849212534411379389685292617832276623404103400293226202585648036746870533) (((3465 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_73cc1160d3a11bad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082E2AtanH1 = N3.frac (8741214438229005575411667293191907756883099428773350596061198225628091686846447408187) (((3465 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_dee8961a15e388d4
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1326591568451549761 : Int) * (8741214438229005575411667293191907756883099428773350596061198225628091686846447408187 : Int) * (((3465 * 2 ^ 340 : Nat) : Int) : Int) = (-11596021371781548939798162690814574478967236538670953135844402562915429535857382518537928538081909293307 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082E2AtanDown ^ 2)) * q11EdgeS000G015082E2AtanH1) = N3.frac (-11596021371781548939798162690814574478967236538670953135844402562915429535857382518537928538081909293307) (((3465 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) + (-11596021371781548939798162690814574478967236538670953135844402562915429535857382518537928538081909293307 : Int) * 1) * (((3465 * 2 ^ 340 : Nat) : Int) : Int) = (7749119510274310040641739339478844849212534411379389685292617832276623404103400293226202585648036746870533 : Int) * 1 * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G015082E2AtanDown ^ 2)) * q11EdgeS000G015082E2AtanH1)) = N3.frac (7749119510274310040641739339478844849212534411379389685292617832276623404103400293226202585648036746870533) (((3465 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7749119510274310040641739339478844849212534411379389685292617832276623404103400293226202585648036746870533 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) = (7749119510274310040641739339478844849212534411379389685292617832276623404103400293226202585648036746870533 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G015082E2AtanDown ^ 2)) * q11EdgeS000G015082E2AtanH1)) = q11EdgeS000G015082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082E2AtanDown ^ 2) 0 5 q11EdgeS000G015082E2AtanH1 q11EdgeS000G015082E2AtanH0 q11EdgeS000G015082E2AtanH1_exact hBridge33
theorem q11EdgeS000G015082E2AtanP0_exact : (q11EdgeS000G015082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G015082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G015082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G015082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_704e2198d064323c : q11EdgeS000G015082E2AtanP1 = N3.frac (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS000G015082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082E2AtanP1_exact : (q11EdgeS000G015082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G015082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G015082E2AtanP1 = N3.frac (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_704e2198d064323c
  have hBridge2 : q11EdgeS000G015082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G015082E2AtanDown = N3.frac (1151777569) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1151777569 : Int) * (1151777569 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1326591568451549761 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanDown) = N3.frac (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082E2AtanDown ^ 2) = (q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanDown) := pow_two q11EdgeS000G015082E2AtanDown
  have hBridge10 : (q11EdgeS000G015082E2AtanDown ^ 2) = N3.frac (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1326591568451549761 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1326591568451549761 : Int) * 1 * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082E2AtanP0 * (q11EdgeS000G015082E2AtanDown ^ 2)) = N3.frac (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1326591568451549761 : Int) * ((1 * 2 ^ 68 : Nat) : Int) = (1326591568451549761 : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082E2AtanP0 * (q11EdgeS000G015082E2AtanDown ^ 2)) = q11EdgeS000G015082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082E2AtanDown ^ 2) 0 q11EdgeS000G015082E2AtanP0 q11EdgeS000G015082E2AtanP1 q11EdgeS000G015082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_79062856de85011b : q11EdgeS000G015082E2AtanP2 = N3.frac (1759845189486742835153927682659157121) (((1 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS000G015082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082E2AtanP2_exact : (q11EdgeS000G015082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G015082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G015082E2AtanP2 = N3.frac (1759845189486742835153927682659157121) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_79062856de85011b
  have hBridge2 : q11EdgeS000G015082E2AtanP1 = N3.frac (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_704e2198d064323c
  have hBridge3 : q11EdgeS000G015082E2AtanDown = N3.frac (1151777569) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1151777569 : Int) * (1151777569 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1326591568451549761 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanDown) = N3.frac (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082E2AtanDown ^ 2) = (q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanDown) := pow_two q11EdgeS000G015082E2AtanDown
  have hBridge10 : (q11EdgeS000G015082E2AtanDown ^ 2) = N3.frac (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1326591568451549761 : Int) * (1326591568451549761 : Int) * (((1 * 2 ^ 136 : Nat) : Int) : Int) = (1759845189486742835153927682659157121 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082E2AtanP1 * (q11EdgeS000G015082E2AtanDown ^ 2)) = N3.frac (1759845189486742835153927682659157121) (((1 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1759845189486742835153927682659157121 : Int) * ((1 * 2 ^ 136 : Nat) : Int) = (1759845189486742835153927682659157121 : Int) * ((1 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082E2AtanP1 * (q11EdgeS000G015082E2AtanDown ^ 2)) = q11EdgeS000G015082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082E2AtanDown ^ 2) 1 q11EdgeS000G015082E2AtanP1 q11EdgeS000G015082E2AtanP2 q11EdgeS000G015082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ea31e6a63ce60d9c : q11EdgeS000G015082E2AtanP3 = N3.frac (2334595790153132967609352885779636098021781970448998081) (((1 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS000G015082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082E2AtanP3_exact : (q11EdgeS000G015082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G015082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G015082E2AtanP3 = N3.frac (2334595790153132967609352885779636098021781970448998081) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_ea31e6a63ce60d9c
  have hBridge2 : q11EdgeS000G015082E2AtanP2 = N3.frac (1759845189486742835153927682659157121) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_79062856de85011b
  have hBridge3 : q11EdgeS000G015082E2AtanDown = N3.frac (1151777569) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1151777569 : Int) * (1151777569 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1326591568451549761 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanDown) = N3.frac (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082E2AtanDown ^ 2) = (q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanDown) := pow_two q11EdgeS000G015082E2AtanDown
  have hBridge10 : (q11EdgeS000G015082E2AtanDown ^ 2) = N3.frac (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1759845189486742835153927682659157121 : Int) * (1326591568451549761 : Int) * (((1 * 2 ^ 204 : Nat) : Int) : Int) = (2334595790153132967609352885779636098021781970448998081 : Int) * ((1 * 2 ^ 136 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082E2AtanP2 * (q11EdgeS000G015082E2AtanDown ^ 2)) = N3.frac (2334595790153132967609352885779636098021781970448998081) (((1 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2334595790153132967609352885779636098021781970448998081 : Int) * ((1 * 2 ^ 204 : Nat) : Int) = (2334595790153132967609352885779636098021781970448998081 : Int) * ((1 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082E2AtanP2 * (q11EdgeS000G015082E2AtanDown ^ 2)) = q11EdgeS000G015082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082E2AtanDown ^ 2) 2 q11EdgeS000G015082E2AtanP2 q11EdgeS000G015082E2AtanP3 q11EdgeS000G015082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1055dd1577be2625 : q11EdgeS000G015082E2AtanP4 = N3.frac (3097055090959629794688638001136956390682572421060774249853135154165008641) (((1 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS000G015082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082E2AtanP4_exact : (q11EdgeS000G015082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G015082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G015082E2AtanP4 = N3.frac (3097055090959629794688638001136956390682572421060774249853135154165008641) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_1055dd1577be2625
  have hBridge2 : q11EdgeS000G015082E2AtanP3 = N3.frac (2334595790153132967609352885779636098021781970448998081) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_ea31e6a63ce60d9c
  have hBridge3 : q11EdgeS000G015082E2AtanDown = N3.frac (1151777569) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1151777569 : Int) * (1151777569 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1326591568451549761 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanDown) = N3.frac (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082E2AtanDown ^ 2) = (q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanDown) := pow_two q11EdgeS000G015082E2AtanDown
  have hBridge10 : (q11EdgeS000G015082E2AtanDown ^ 2) = N3.frac (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2334595790153132967609352885779636098021781970448998081 : Int) * (1326591568451549761 : Int) * (((1 * 2 ^ 272 : Nat) : Int) : Int) = (3097055090959629794688638001136956390682572421060774249853135154165008641 : Int) * ((1 * 2 ^ 204 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082E2AtanP3 * (q11EdgeS000G015082E2AtanDown ^ 2)) = N3.frac (3097055090959629794688638001136956390682572421060774249853135154165008641) (((1 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3097055090959629794688638001136956390682572421060774249853135154165008641 : Int) * ((1 * 2 ^ 272 : Nat) : Int) = (3097055090959629794688638001136956390682572421060774249853135154165008641 : Int) * ((1 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082E2AtanP3 * (q11EdgeS000G015082E2AtanDown ^ 2)) = q11EdgeS000G015082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082E2AtanDown ^ 2) 3 q11EdgeS000G015082E2AtanP3 q11EdgeS000G015082E2AtanP4 q11EdgeS000G015082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8294e3b3e2b19217 : q11EdgeS000G015082E2AtanP5 = N3.frac (4108527170696992400162172452152794319892124724808706939001878312875818007761646894406484801) (((1 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS000G015082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082E2AtanP5_exact : (q11EdgeS000G015082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G015082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G015082E2AtanP5 = N3.frac (4108527170696992400162172452152794319892124724808706939001878312875818007761646894406484801) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_8294e3b3e2b19217
  have hBridge2 : q11EdgeS000G015082E2AtanP4 = N3.frac (3097055090959629794688638001136956390682572421060774249853135154165008641) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_1055dd1577be2625
  have hBridge3 : q11EdgeS000G015082E2AtanDown = N3.frac (1151777569) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1151777569 : Int) * (1151777569 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1326591568451549761 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanDown) = N3.frac (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082E2AtanDown ^ 2) = (q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanDown) := pow_two q11EdgeS000G015082E2AtanDown
  have hBridge10 : (q11EdgeS000G015082E2AtanDown ^ 2) = N3.frac (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3097055090959629794688638001136956390682572421060774249853135154165008641 : Int) * (1326591568451549761 : Int) * (((1 * 2 ^ 340 : Nat) : Int) : Int) = (4108527170696992400162172452152794319892124724808706939001878312875818007761646894406484801 : Int) * ((1 * 2 ^ 272 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082E2AtanP4 * (q11EdgeS000G015082E2AtanDown ^ 2)) = N3.frac (4108527170696992400162172452152794319892124724808706939001878312875818007761646894406484801) (((1 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4108527170696992400162172452152794319892124724808706939001878312875818007761646894406484801 : Int) * ((1 * 2 ^ 340 : Nat) : Int) = (4108527170696992400162172452152794319892124724808706939001878312875818007761646894406484801 : Int) * ((1 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082E2AtanP4 * (q11EdgeS000G015082E2AtanDown ^ 2)) = q11EdgeS000G015082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082E2AtanDown ^ 2) 4 q11EdgeS000G015082E2AtanP4 q11EdgeS000G015082E2AtanP5 q11EdgeS000G015082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5ef22d1296a6dea3 : q11EdgeS000G015082E2AtanP6 = N3.frac (5450337503400731263005452929299825724417565540164997503532544495048465730929318167997296901662398416741682561) (((1 * 2 ^ 408 : Nat) : Int)) := by simp only [q11EdgeS000G015082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082E2AtanP6_exact : (q11EdgeS000G015082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G015082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G015082E2AtanP6 = N3.frac (5450337503400731263005452929299825724417565540164997503532544495048465730929318167997296901662398416741682561) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_5ef22d1296a6dea3
  have hBridge2 : q11EdgeS000G015082E2AtanP5 = N3.frac (4108527170696992400162172452152794319892124724808706939001878312875818007761646894406484801) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_8294e3b3e2b19217
  have hBridge3 : q11EdgeS000G015082E2AtanDown = N3.frac (1151777569) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1151777569 : Int) * (1151777569 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1326591568451549761 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanDown) = N3.frac (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082E2AtanDown ^ 2) = (q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanDown) := pow_two q11EdgeS000G015082E2AtanDown
  have hBridge10 : (q11EdgeS000G015082E2AtanDown ^ 2) = N3.frac (1326591568451549761) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4108527170696992400162172452152794319892124724808706939001878312875818007761646894406484801 : Int) * (1326591568451549761 : Int) * (((1 * 2 ^ 408 : Nat) : Int) : Int) = (5450337503400731263005452929299825724417565540164997503532544495048465730929318167997296901662398416741682561 : Int) * ((1 * 2 ^ 340 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082E2AtanP5 * (q11EdgeS000G015082E2AtanDown ^ 2)) = N3.frac (5450337503400731263005452929299825724417565540164997503532544495048465730929318167997296901662398416741682561) (((1 * 2 ^ 408 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5450337503400731263005452929299825724417565540164997503532544495048465730929318167997296901662398416741682561 : Int) * ((1 * 2 ^ 408 : Nat) : Int) = (5450337503400731263005452929299825724417565540164997503532544495048465730929318167997296901662398416741682561 : Int) * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082E2AtanP5 * (q11EdgeS000G015082E2AtanDown ^ 2)) = q11EdgeS000G015082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082E2AtanDown ^ 2) 5 q11EdgeS000G015082E2AtanP5 q11EdgeS000G015082E2AtanP6 q11EdgeS000G015082E2AtanP5_exact hBridge19
def q11EdgeS000G015082E2AtanSeries : QI := ⟨((34245541092810087261877666855721344756927178484818586214405825776326566099402181513222919867320265750916130047228969753368277631798445271 : Rat) / (45045 * 2 ^ 442)), ((34245541093275400548516371727620312675509727128808577407917916002298291025059940878150883788345494469449497379585789296089731947595201321 : Rat) / (45045 * 2 ^ 442))⟩
def q11EdgeS000G015082E2AtanShifted : QI := ⟨((34245541092810087261877666855721344756927178484818586214405825776326566099402181513222919867320265750916130047228969753368277631798445271 : Rat) / (45045 * 2 ^ 442)), ((34245541093275400548516371727620312675509727128808577407917916002298291025059940878150883788345494469449497379585789296089731947595201321 : Rat) / (45045 * 2 ^ 442))⟩
def q11EdgeS000G015082E2AtanPositive : QI := ⟨((14673729090471846313035804885961650737233080545092539342308003851662387749259263500949448188735747064116503856156165503042862564789551920647652094406203 : Rat) / (859165191650390625 * 2 ^ 442)), ((14673729090480721459695590205373706947486693113425370980654488944875407002682774061183592272775362064980555701428898431374832486122079226466770215866821 : Rat) / (859165191650390625 * 2 ^ 442))⟩
def q11EdgeS000G015082E2AtanValue : QI := ⟨((826752602245 : Rat) / 549755813888), ((413376301123 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_18d986c407d5477f : q11EdgeS000G015082E2AtanSeries.lo = N3.frac (34245541092810087261877666855721344756927178484818586214405825776326566099402181513222919867320265750916130047228969753368277631798445271) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G015082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c00433b198e48c92 : q11EdgeS000G015082E2AtanSeries.hi = N3.frac (34245541093275400548516371727620312675509727128808577407917916002298291025059940878150883788345494469449497379585789296089731947595201321) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G015082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082E2AtanSeries_exact : atser q11EdgeS000G015082E2AtanRatio = q11EdgeS000G015082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G015082E2AtanRatio q11EdgeS000G015082E2AtanDown q11EdgeS000G015082E2AtanUp q11EdgeS000G015082E2AtanH0 q11EdgeS000G015082E2AtanP6 q11EdgeS000G015082E2AtanSeries
    q11EdgeS000G015082E2AtanDown_exact q11EdgeS000G015082E2AtanUp_exact q11EdgeS000G015082E2AtanH0_exact q11EdgeS000G015082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082E2AtanDown = N3.frac (1151777569) (17179869184) := rfl
  have hBridge5 : q11EdgeS000G015082E2AtanUp = N3.frac (73713764417) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G015082E2AtanH0 = N3.frac (7749119510274310040641739339478844849212534411379389685292617832276623404103400293226202585648036746870533) (((3465 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_73cc1160d3a11bad
  have hBridge7 : q11EdgeS000G015082E2AtanP6 = N3.frac (5450337503400731263005452929299825724417565540164997503532544495048465730929318167997296901662398416741682561) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_5ef22d1296a6dea3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt10 : (0 : Int) * 17179869184 ≤ (1151777569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1151777569 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G015082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1151777569 : Int) * (7749119510274310040641739339478844849212534411379389685292617832276623404103400293226202585648036746870533 : Int) * (((3465 * 2 ^ 374 : Nat) : Int) : Int) = (8925262031434215341762633736356609647354184448667399388430006420505619039906719014365962781199210053933210856474277 : Int) * 17179869184 * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanH0) = N3.frac (8925262031434215341762633736356609647354184448667399388430006420505619039906719014365962781199210053933210856474277) (((3465 * 2 ^ 374 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1151777569 : Int) * (5450337503400731263005452929299825724417565540164997503532544495048465730929318167997296901662398416741682561 : Int) * (((1 * 2 ^ 442 : Nat) : Int) : Int) = (6277576479896423486926720208652882144993327578749412683509783010891254396749578190363460223967949307144184041078274209 : Int) * 17179869184 * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanP6) = N3.frac (6277576479896423486926720208652882144993327578749412683509783010891254396749578190363460223967949307144184041078274209) (((1 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6277576479896423486926720208652882144993327578749412683509783010891254396749578190363460223967949307144184041078274209 : Int) * 1 * (((13 * 2 ^ 442 : Nat) : Int) : Int) = (6277576479896423486926720208652882144993327578749412683509783010891254396749578190363460223967949307144184041078274209 : Int) * ((1 * 2 ^ 442 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanP6) / (13 : Rat)) = N3.frac (6277576479896423486926720208652882144993327578749412683509783010891254396749578190363460223967949307144184041078274209) (((13 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((8925262031434215341762633736356609647354184448667399388430006420505619039906719014365962781199210053933210856474277 : Int) * ((13 * 2 ^ 442 : Nat) : Int) - (6277576479896423486926720208652882144993327578749412683509783010891254396749578190363460223967949307144184041078274209 : Int) * ((3465 * 2 ^ 374 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (34245541092810087261877666855721344756927178484818586214405825776326566099402181513222919867320265750916130047228969753368277631798445271 : Int) * ((3465 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanH0) - ((q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanP6) / (13 : Rat))) = N3.frac (34245541092810087261877666855721344756927178484818586214405825776326566099402181513222919867320265750916130047228969753368277631798445271) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((8925262031434215341762633736356609647354184448667399388430006420505619039906719014365962781199210053933210856474277 : Int) * ((13 * 2 ^ 442 : Nat) : Int) + (6277576479896423486926720208652882144993327578749412683509783010891254396749578190363460223967949307144184041078274209 : Int) * ((3465 * 2 ^ 374 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (34245541092810130765482672537936109159098224449291851018165946509756462822198446989615889341897124969695482145117668262563682304238713641 : Int) * ((3465 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanH0) + ((q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanP6) / (13 : Rat))) = N3.frac (34245541092810130765482672537936109159098224449291851018165946509756462822198446989615889341897124969695482145117668262563682304238713641) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((73713764417 : Int) * 17179869184 - (1151777569 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge43 : (q11EdgeS000G015082E2AtanUp - q11EdgeS000G015082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((34245541092810130765482672537936109159098224449291851018165946509756462822198446989615889341897124969695482145117668262563682304238713641 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 442 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (34245541093275400548516371727620312675509727128808577407917916002298291025059940878150883788345494469449497379585789296089731947595201321 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanH0) + ((q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G015082E2AtanUp - q11EdgeS000G015082E2AtanDown)) = N3.frac (34245541093275400548516371727620312675509727128808577407917916002298291025059940878150883788345494469449497379585789296089731947595201321) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G015082E2AtanSeries.lo = N3.frac (34245541092810087261877666855721344756927178484818586214405825776326566099402181513222919867320265750916130047228969753368277631798445271) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_18d986c407d5477f
  have hBridge52 : q11EdgeS000G015082E2AtanSeries.hi = N3.frac (34245541093275400548516371727620312675509727128808577407917916002298291025059940878150883788345494469449497379585789296089731947595201321) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_c00433b198e48c92
  have hInt53 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (34245541092810087261877666855721344756927178484818586214405825776326566099402181513222919867320265750916130047228969753368277631798445271 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (34245541092810087261877666855721344756927178484818586214405825776326566099402181513222919867320265750916130047228969753368277631798445271 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanH0) - ((q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanP6) / (13 : Rat))) = q11EdgeS000G015082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (34245541093275400548516371727620312675509727128808577407917916002298291025059940878150883788345494469449497379585789296089731947595201321 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (34245541093275400548516371727620312675509727128808577407917916002298291025059940878150883788345494469449497379585789296089731947595201321 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanH0) + ((q11EdgeS000G015082E2AtanDown * q11EdgeS000G015082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G015082E2AtanUp - q11EdgeS000G015082E2AtanDown)) = q11EdgeS000G015082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_93a3687d58227567 : q11EdgeS000G015082E2AtanShifted.lo = N3.frac (34245541092810087261877666855721344756927178484818586214405825776326566099402181513222919867320265750916130047228969753368277631798445271) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G015082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_919980ada2098218 : q11EdgeS000G015082E2AtanShifted.hi = N3.frac (34245541093275400548516371727620312675509727128808577407917916002298291025059940878150883788345494469449497379585789296089731947595201321) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G015082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082E2AtanShifted_exact : atanS q11EdgeS000G015082E2AtanReduced = q11EdgeS000G015082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G015082E2AtanReduced q11EdgeS000G015082E2AtanRatio q11EdgeS000G015082E2AtanIndex q11EdgeS000G015082E2AtanSeries q11EdgeS000G015082E2AtanShifted
    q11EdgeS000G015082E2AtanIndex_exact q11EdgeS000G015082E2AtanRatio_exact q11EdgeS000G015082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082E2AtanSeries.lo = N3.frac (34245541092810087261877666855721344756927178484818586214405825776326566099402181513222919867320265750916130047228969753368277631798445271) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_18d986c407d5477f
  have hBridge5 : q11EdgeS000G015082E2AtanSeries.hi = N3.frac (34245541093275400548516371727620312675509727128808577407917916002298291025059940878150883788345494469449497379585789296089731947595201321) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_c00433b198e48c92
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) + (34245541092810087261877666855721344756927178484818586214405825776326566099402181513222919867320265750916130047228969753368277631798445271 : Int) * 1) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (34245541092810087261877666855721344756927178484818586214405825776326566099402181513222919867320265750916130047228969753368277631798445271 : Int) * 1 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G015082E2AtanSeries.lo) = N3.frac (34245541092810087261877666855721344756927178484818586214405825776326566099402181513222919867320265750916130047228969753368277631798445271) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) + (34245541093275400548516371727620312675509727128808577407917916002298291025059940878150883788345494469449497379585789296089731947595201321 : Int) * 1) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (34245541093275400548516371727620312675509727128808577407917916002298291025059940878150883788345494469449497379585789296089731947595201321 : Int) * 1 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G015082E2AtanSeries.hi) = N3.frac (34245541093275400548516371727620312675509727128808577407917916002298291025059940878150883788345494469449497379585789296089731947595201321) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G015082E2AtanShifted.lo = N3.frac (34245541092810087261877666855721344756927178484818586214405825776326566099402181513222919867320265750916130047228969753368277631798445271) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_93a3687d58227567
  have hBridge17 : q11EdgeS000G015082E2AtanShifted.hi = N3.frac (34245541093275400548516371727620312675509727128808577407917916002298291025059940878150883788345494469449497379585789296089731947595201321) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_919980ada2098218
  have hInt18 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (34245541092810087261877666855721344756927178484818586214405825776326566099402181513222919867320265750916130047228969753368277631798445271 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (34245541092810087261877666855721344756927178484818586214405825776326566099402181513222919867320265750916130047228969753368277631798445271 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G015082E2AtanSeries.lo) = q11EdgeS000G015082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (34245541093275400548516371727620312675509727128808577407917916002298291025059940878150883788345494469449497379585789296089731947595201321 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (34245541093275400548516371727620312675509727128808577407917916002298291025059940878150883788345494469449497379585789296089731947595201321 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G015082E2AtanSeries.hi) = q11EdgeS000G015082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G015082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_829e2d4ec4fa6dcd : q11EdgeS000G015082E2AtanPositive.lo = N3.frac (14673729090471846313035804885961650737233080545092539342308003851662387749259263500949448188735747064116503856156165503042862564789551920647652094406203) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G015082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b45012c17900f7bc : q11EdgeS000G015082E2AtanPositive.hi = N3.frac (14673729090480721459695590205373706947486693113425370980654488944875407002682774061183592272775362064980555701428898431374832486122079226466770215866821) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G015082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082E2AtanPositive_exact : atanP q11EdgeS000G015082E2AtanMagnitude = q11EdgeS000G015082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G015082E2AtanMagnitude q11EdgeS000G015082E2AtanReduced q11EdgeS000G015082E2AtanShifted q11EdgeS000G015082E2AtanPositive
    q11EdgeS000G015082E2AtanReduced_exact q11EdgeS000G015082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082E2AtanMagnitude = N3.frac (2030480386952561583329) (136128030950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt7 : (1 : Int) * 136128030950000000000 < (2030480386952561583329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1894352356002561583328 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G015082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G015082E2AtanShifted.lo = N3.frac (34245541092810087261877666855721344756927178484818586214405825776326566099402181513222919867320265750916130047228969753368277631798445271) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_93a3687d58227567
  have hBridge24 : q11EdgeS000G015082E2AtanShifted.hi = N3.frac (34245541093275400548516371727620312675509727128808577407917916002298291025059940878150883788345494469449497379585789296089731947595201321) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_919980ada2098218
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) - (34245541093275400548516371727620312675509727128808577407917916002298291025059940878150883788345494469449497379585789296089731947595201321 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) = (14673729090471846313035804885961650737233080545092539342308003851662387749259263500949448188735747064116503856156165503042862564789551920647652094406203 : Int) * 100000000000000000000 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G015082E2AtanShifted.hi) = N3.frac (14673729090471846313035804885961650737233080545092539342308003851662387749259263500949448188735747064116503856156165503042862564789551920647652094406203) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) - (34245541092810087261877666855721344756927178484818586214405825776326566099402181513222919867320265750916130047228969753368277631798445271 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) = (14673729090480721459695590205373706947486693113425370980654488944875407002682774061183592272775362064980555701428898431374832486122079226466770215866821 : Int) * 200000000000000000000 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G015082E2AtanShifted.lo) = N3.frac (14673729090480721459695590205373706947486693113425370980654488944875407002682774061183592272775362064980555701428898431374832486122079226466770215866821) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G015082E2AtanPositive.lo = N3.frac (14673729090471846313035804885961650737233080545092539342308003851662387749259263500949448188735747064116503856156165503042862564789551920647652094406203) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_829e2d4ec4fa6dcd
  have hBridge46 : q11EdgeS000G015082E2AtanPositive.hi = N3.frac (14673729090480721459695590205373706947486693113425370980654488944875407002682774061183592272775362064980555701428898431374832486122079226466770215866821) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_b45012c17900f7bc
  have hInt47 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (14673729090471846313035804885961650737233080545092539342308003851662387749259263500949448188735747064116503856156165503042862564789551920647652094406203 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) = (14673729090471846313035804885961650737233080545092539342308003851662387749259263500949448188735747064116503856156165503042862564789551920647652094406203 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G015082E2AtanShifted.hi) = q11EdgeS000G015082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (14673729090480721459695590205373706947486693113425370980654488944875407002682774061183592272775362064980555701428898431374832486122079226466770215866821 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) = (14673729090480721459695590205373706947486693113425370980654488944875407002682774061183592272775362064980555701428898431374832486122079226466770215866821 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G015082E2AtanShifted.lo) = q11EdgeS000G015082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G015082E2AtanValue_exact : atanI q11EdgeS000G015082E2AtanArgument = q11EdgeS000G015082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G015082E2AtanArgument q11EdgeS000G015082E2AtanMagnitude q11EdgeS000G015082E2AtanPositive q11EdgeS000G015082E2AtanValue
    q11EdgeS000G015082E2AtanMagnitude_exact q11EdgeS000G015082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082E2AtanArgument = N3.frac (2030480386952561583329) (136128030950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt7 : (0 : Int) * 136128030950000000000 ≤ (2030480386952561583329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2030480386952561583329 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G015082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G015082E2AtanPositive.lo = N3.frac (14673729090471846313035804885961650737233080545092539342308003851662387749259263500949448188735747064116503856156165503042862564789551920647652094406203) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_829e2d4ec4fa6dcd
  have hBridge10 : q11EdgeS000G015082E2AtanPositive.hi = N3.frac (14673729090480721459695590205373706947486693113425370980654488944875407002682774061183592272775362064980555701428898431374832486122079226466770215866821) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_b45012c17900f7bc
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1653505204490 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) ≤ (14673729090471846313035804885961650737233080545092539342308003851662387749259263500949448188735747064116503856156165503042862564789551920647652094406203 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7877422522624865013908322957564414689814155611460335296175711598365964615346873271514996824931648344256857157096472319576538606503138473099884681494528 rfl
  have hInt13 : (14673729090471846313035804885961650737233080545092539342308003851662387749259263500949448188735747064116503856156165503042862564789551920647652094406203 : Int) * 1099511627776 < ((1653505204490 : Int)+1) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1879992037662018216537744770929741983724462205750887956055089394507911697942533462065913106549677225696032459915748297066909904370461526900115318505471 rfl
  have hBridge14 : (rdn q11EdgeS000G015082E2AtanPositive.lo) = N3.frac (1653505204490) 1099511627776 := root129_rdn_cert (1653505204490 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1653505204492 : Int)-1) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) < (14673729090480721459695590205373706947486693113425370980654488944875407002682774061183592272775362064980555701428898431374832486122079226466770215866821 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7878334912989267608920270244229514808359283015945877970710799852804445093426924074451718161831613652983040238483648407930855092775861221083260540420095 rfl
  have hInt17 : (14673729090480721459695590205373706947486693113425370980654488944875407002682774061183592272775362064980555701428898431374832486122079226466770215866821 : Int) * 1099511627776 ≤ (1653505204492 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1879079647297615621525797484264641865179334801265345281520001140069431219862482659129191769649711916969849378528572208712593418097738778916739459579904 rfl
  have hBridge18 : (rup q11EdgeS000G015082E2AtanPositive.hi) = N3.frac (1653505204492) 1099511627776 := root129_rup_cert (1653505204492 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G015082E2AtanValue.lo = N3.frac (826752602245) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G015082E2AtanValue.hi = N3.frac (413376301123) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1653505204490 : Int) * 549755813888 = (826752602245 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G015082E2AtanPositive.lo) = q11EdgeS000G015082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1653505204492 : Int) * 274877906944 = (413376301123 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G015082E2AtanPositive.hi) = q11EdgeS000G015082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G015082E2 : EV := ⟨⟨((-802815136833 : Rat) / 1099511627776), ((-100351892103 : Rat) / 137438953472)⟩, ⟨((-1977063835387 : Rat) / 2199023255552), ((-988531917675 : Rat) / 1099511627776)⟩, ⟨((826752602245 : Rat) / 549755813888), ((413376301123 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G015082E2AtU_exact : edge q11EdgeS000G015082E2U q11EdgeS000G015082Y = q11EdgeS000G015082E2 := by
  refine q11Edge082_exact q11EdgeS000G015082E2U q11EdgeS000G015082Y q11EdgeS000G015082E2LogArgument q11EdgeS000G015082E2AtanArgument q11EdgeS000G015082E2LogValue q11EdgeS000G015082E2AtanValue q11EdgeS000G015082E2
    q11EdgeS000G015082E2LogArgument_exact q11EdgeS000G015082E2AtanArgument_exact q11EdgeS000G015082E2LogValue_exact q11EdgeS000G015082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082E2U = N3.frac (2030480386952561583329) (5000706731023829605000) := rfl
  have hBridge5 : q11EdgeS000G015082Y = N3.frac (27225606190000000) (1000141346204765921) := rfl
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
  have hInt17 : 0 < (5000706731023829605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000706731023829604999 rfl
  have hInt18 : (0 : Int) * 5000706731023829605000 ≤ (2030480386952561583329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2030480386952561583329 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G015082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000141346204765921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000141346204765920 rfl
  have hInt22 : (0 : Int) * 1000141346204765921 ≤ (27225606190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27225606190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G015082E2LogValue.lo = N3.frac (-1977063835387) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G015082E2LogValue.hi = N3.frac (-988531917675) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1977063835387 : Int) * (2199023255552 : Int) = (-1977063835387 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082E2LogValue.lo) = N3.frac (-1977063835387) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-988531917675 : Int) * (1099511627776 : Int) = (-988531917675 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082E2LogValue.hi) = N3.frac (-988531917675) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G015082E2AtanValue.lo = N3.frac (826752602245) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G015082E2AtanValue.hi = N3.frac (413376301123) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1977063835387 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4176087090939 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4176087090939) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10996670395716821376077618216960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2030480386952561583329 : Int) * (-4176087090939 : Int) * (10996670395716821376077618216960000 : Int) = (-8479462932357417953918651449355931 : Int) * 5000706731023829605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082E2LogValue.lo) - (1 : Rat))) = N3.frac (-8479462932357417953918651449355931) (10996670395716821376077618216960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295574373326883350030319616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (27225606190000000 : Int) * (826752602245 : Int) * (4295574373326883350030319616 : Int) = (175850318478750624191796875 : Int) * 1000141346204765921 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G015082Y * q11EdgeS000G015082E2AtanValue.lo) = N3.frac (175850318478750624191796875) (4295574373326883350030319616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10996670395716821376077618216960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295574373326883350030319616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10996670395716821376077618216960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8479462932357417953918651449355931 : Int) * 4295574373326883350030319616 + (175850318478750624191796875 : Int) * 10996670395716821376077618216960000) * (10996670395716821376077618216960000 : Int) = (-8029286117051816355987651449355931 : Int) * 10996670395716821376077618216960000 * 4295574373326883350030319616 := rfl
  have hBridge57 : ((q11EdgeS000G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082E2AtanValue.lo)) = N3.frac (-8029286117051816355987651449355931) (10996670395716821376077618216960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-988531917675 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2088043545451 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2088043545451) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5498335197858410688038809108480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2030480386952561583329 : Int) * (-2088043545451 : Int) * (5498335197858410688038809108480000 : Int) = (-4239731466141145089800703335386379 : Int) * 5000706731023829605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082E2LogValue.hi) - (1 : Rat))) = N3.frac (-4239731466141145089800703335386379) (5498335197858410688038809108480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2147787186663441675015159808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (27225606190000000 : Int) * (413376301123 : Int) * (2147787186663441675015159808 : Int) = (87925159239481662120078125 : Int) * 1000141346204765921 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G015082Y * q11EdgeS000G015082E2AtanValue.hi) = N3.frac (87925159239481662120078125) (2147787186663441675015159808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5498335197858410688038809108480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2147787186663441675015159808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5498335197858410688038809108480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4239731466141145089800703335386379 : Int) * 2147787186663441675015159808 + (87925159239481662120078125 : Int) * 5498335197858410688038809108480000) * (5498335197858410688038809108480000 : Int) = (-4014643058488072034773303335386379 : Int) * 5498335197858410688038809108480000 * 2147787186663441675015159808 := rfl
  have hBridge77 : ((q11EdgeS000G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082E2AtanValue.hi)) = N3.frac (-4014643058488072034773303335386379) (5498335197858410688038809108480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10996670395716821376077618216960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-802815136833 : Int) * 10996670395716821376077618216960000 ≤ (-8029286117051816355987651449355931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5919138446169092440810560677740544 rfl
  have hInt80 : (-8029286117051816355987651449355931 : Int) * 1099511627776 < ((-802815136833 : Int)+1) * 10996670395716821376077618216960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5077531949547728935267057539219455 rfl
  have hBridge81 : (rdn ((q11EdgeS000G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082E2AtanValue.lo))) = N3.frac (-802815136833) 1099511627776 := root129_rdn_cert (-802815136833 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5498335197858410688038809108480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-802815136824 : Int)-1) * 5498335197858410688038809108480000 < (-4014643058488072034773303335386379 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 574167061379699895139831587536895 rfl
  have hInt84 : (-4014643058488072034773303335386379 : Int) * 1099511627776 ≤ (-802815136824 : Int) * 5498335197858410688038809108480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4924168136478710792898977520943104 rfl
  have hBridge85 : (rup ((q11EdgeS000G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082E2AtanValue.hi))) = N3.frac (-802815136824) 1099511627776 := root129_rup_cert (-802815136824 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G015082E2.g.lo = N3.frac (-802815136833) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-802815136833 : Int) * 1099511627776 = (-802815136833 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082E2AtanValue.lo))) = q11EdgeS000G015082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G015082E2.g.hi = N3.frac (-100351892103) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-802815136824 : Int) * 137438953472 = (-100351892103 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082E2AtanValue.hi))) = q11EdgeS000G015082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G015082E2.l.lo = N3.frac (-1977063835387) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1977063835387 : Int) * 2199023255552 = (-1977063835387 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082E2LogValue.lo) = q11EdgeS000G015082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G015082E2.l.hi = N3.frac (-988531917675) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-988531917675 : Int) * 1099511627776 = (-988531917675 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082E2LogValue.hi) = q11EdgeS000G015082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G015082E2.a.lo = N3.frac (826752602245) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (826752602245 : Int) * 549755813888 = (826752602245 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G015082E2AtanValue.lo = q11EdgeS000G015082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G015082E2.a.hi = N3.frac (413376301123) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (413376301123 : Int) * 274877906944 = (413376301123 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G015082E2AtanValue.hi = q11EdgeS000G015082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G015082E2_exact : edge (q11EdgeS000G015082X - 2) q11EdgeS000G015082Y = q11EdgeS000G015082E2 := by
  rw [q11EdgeS000G015082E2U_exact]
  exact q11EdgeS000G015082E2AtU_exact

end Li2Lean.P0.Q11Data
end
