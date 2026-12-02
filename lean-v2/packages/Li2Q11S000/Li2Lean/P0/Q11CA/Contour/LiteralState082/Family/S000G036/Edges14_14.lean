/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G036.Coordinates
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
def q11EdgeS000G036082E0U : Rat := ((481256444493095870201 : Rat) / 200156827609215245000)
def q11EdgeS000G036082E0LogArgument : Rat := ((231772249299233399592081187697281439780401 : Rat) / 40062755638585110169598444740410025000000)
def q11EdgeS000G036082E0AtanArgument : Rat := ((481256444493095870201 : Rat) / 12825128970000000000)
theorem q11EdgeS000G036082E0U_exact : q11EdgeS000G036082X = q11EdgeS000G036082E0U := by
  have hBridge1 : q11EdgeS000G036082X = N3.frac (481256444493095870201) (200156827609215245000) := rfl
  have hBridge2 : q11EdgeS000G036082E0U = N3.frac (481256444493095870201) (200156827609215245000) := rfl
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481256444493095870201 : Int) * 200156827609215245000 = (481256444493095870201 : Int) * 200156827609215245000 := rfl
  have hBridge6 : q11EdgeS000G036082X = q11EdgeS000G036082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G036082E0LogArgument_exact : q11EdgeS000G036082E0U ^ 2 + q11EdgeS000G036082Y ^ 2 = q11EdgeS000G036082E0LogArgument := by
  have hBridge1 : q11EdgeS000G036082E0U = N3.frac (481256444493095870201) (200156827609215245000) := rfl
  have hInt2 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481256444493095870201 : Int) * (481256444493095870201 : Int) * (40062755638585110169598444740410025000000 : Int) = (231607765366136266331181187697281439780401 : Int) * 200156827609215245000 * 200156827609215245000 := rfl
  have hBridge6 : (q11EdgeS000G036082E0U * q11EdgeS000G036082E0U) = N3.frac (231607765366136266331181187697281439780401) (40062755638585110169598444740410025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082E0U ^ 2) = (q11EdgeS000G036082E0U * q11EdgeS000G036082E0U) := pow_two q11EdgeS000G036082E0U
  have hBridge8 : (q11EdgeS000G036082E0U ^ 2) = N3.frac (231607765366136266331181187697281439780401) (40062755638585110169598444740410025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082Y = N3.frac (2565025794000000) (40031365521843049) := rfl
  have hInt10 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1602510225543404406783937789616401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2565025794000000 : Int) * (2565025794000000 : Int) * (1602510225543404406783937789616401 : Int) = (6579357323885330436000000000000 : Int) * 40031365521843049 * 40031365521843049 := rfl
  have hBridge14 : (q11EdgeS000G036082Y * q11EdgeS000G036082Y) = N3.frac (6579357323885330436000000000000) (1602510225543404406783937789616401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G036082Y ^ 2) = (q11EdgeS000G036082Y * q11EdgeS000G036082Y) := pow_two q11EdgeS000G036082Y
  have hBridge16 : (q11EdgeS000G036082Y ^ 2) = N3.frac (6579357323885330436000000000000) (1602510225543404406783937789616401) := hBridge15.trans hBridge14
  have hInt17 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1602510225543404406783937789616401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((231607765366136266331181187697281439780401 : Int) * 1602510225543404406783937789616401 + (6579357323885330436000000000000 : Int) * 40062755638585110169598444740410025000000) * (40062755638585110169598444740410025000000 : Int) = (231772249299233399592081187697281439780401 : Int) * 40062755638585110169598444740410025000000 * 1602510225543404406783937789616401 := rfl
  have hBridge21 : ((q11EdgeS000G036082E0U ^ 2) + (q11EdgeS000G036082Y ^ 2)) = N3.frac (231772249299233399592081187697281439780401) (40062755638585110169598444740410025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G036082E0LogArgument = N3.frac (231772249299233399592081187697281439780401) (40062755638585110169598444740410025000000) := rfl
  have hInt23 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (231772249299233399592081187697281439780401 : Int) * 40062755638585110169598444740410025000000 = (231772249299233399592081187697281439780401 : Int) * 40062755638585110169598444740410025000000 := rfl
  have hBridge26 : ((q11EdgeS000G036082E0U ^ 2) + (q11EdgeS000G036082Y ^ 2)) = q11EdgeS000G036082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G036082E0AtanArgument_exact : q11EdgeS000G036082E0U / q11EdgeS000G036082Y = q11EdgeS000G036082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G036082E0U = N3.frac (481256444493095870201) (200156827609215245000) := rfl
  have hBridge2 : q11EdgeS000G036082Y = N3.frac (2565025794000000) (40031365521843049) := rfl
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2565025794000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (481256444493095870201 : Int) * 40031365521843049 * (12825128970000000000 : Int) = (481256444493095870201 : Int) * 200156827609215245000 * (2565025794000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G036082E0U / q11EdgeS000G036082Y) = N3.frac (481256444493095870201) (12825128970000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G036082E0AtanArgument = N3.frac (481256444493095870201) (12825128970000000000) := rfl
  have hInt10 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (481256444493095870201 : Int) * 12825128970000000000 = (481256444493095870201 : Int) * 12825128970000000000 := rfl
  have hBridge13 : (q11EdgeS000G036082E0U / q11EdgeS000G036082Y) = q11EdgeS000G036082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G036082E0LogK : Int := 3
def q11EdgeS000G036082E0LogDown : Rat := ((795115934483 : Rat) / 1099511627776)
def q11EdgeS000G036082E0LogUp : Rat := ((198778983621 : Rat) / 274877906944)
def q11EdgeS000G036082E0LogY : Rat := ((-304395693293 : Rat) / 1894627562259)
theorem q11EdgeS000G036082E0LogK_exact : logRed q11EdgeS000G036082E0LogArgument = q11EdgeS000G036082E0LogK := by
  have hBridge1 : q11EdgeS000G036082E0LogArgument = N3.frac (231772249299233399592081187697281439780401) (40062755638585110169598444740410025000000) := rfl
  have hInt2 : (40062755638585110169598444740410025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6650219110793305551310716474554070379601 : Int) * 231772249299233399592081187697281439780401 + (-38473046026739747148710680190261838741766 : Int) * 40062755638585110169598444740410025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G036082E0LogArgument.num = (231772249299233399592081187697281439780401 : Int) ∧ q11EdgeS000G036082E0LogArgument.den = (40062755638585110169598444740410025000000 : Nat) := N3.canonical hInt2 (6650219110793305551310716474554070379601) (-38473046026739747148710680190261838741766) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 231772249299233399592081187697281439780401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (231772249299233399592081187697281439780401 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 231772249299233399592081187697281439780401 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40062755638585110169598444740410025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40062755638585110169598444740410025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40062755638585110169598444740410025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (320502045108680881356787557923280200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (231772249299233399592081187697281439780401 : Int) * 1 * (320502045108680881356787557923280200000000 : Int) = (231772249299233399592081187697281439780401 : Int) * 40062755638585110169598444740410025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G036082E0LogArgument / pow2z (3 : Int)) = N3.frac (231772249299233399592081187697281439780401) (320502045108680881356787557923280200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (320502045108680881356787557923280200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320502045108680881356787557923280199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (231772249299233399592081187697281439780401 : Int) * 3 ≤ (4 : Int) * 320502045108680881356787557923280200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 586691432537023326650906668601276480658797 rfl
  have hBridge42 : (q11EdgeS000G036082E0LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (320502045108680881356787557923280200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320502045108680881356787557923280199999999 rfl
  have hInt45 : (2 : Int) * 320502045108680881356787557923280200000000 ≤ (231772249299233399592081187697281439780401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54312657680338436062668447245283919341203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G036082E0LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G036082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G036082E0LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 231772249299233399592081187697281439780401 : Int) - (Nat.log2 40062755638585110169598444740410025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G036082E0LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G036082E0LogDown_exact : rdn (q11EdgeS000G036082E0LogArgument / pow2z q11EdgeS000G036082E0LogK) = q11EdgeS000G036082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G036082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G036082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G036082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082E0LogArgument = N3.frac (231772249299233399592081187697281439780401) (40062755638585110169598444740410025000000) := rfl
  have hInt10 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (320502045108680881356787557923280200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (231772249299233399592081187697281439780401 : Int) * 1 * (320502045108680881356787557923280200000000 : Int) = (231772249299233399592081187697281439780401 : Int) * 40062755638585110169598444740410025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082E0LogArgument / pow2z q11EdgeS000G036082E0LogK) = N3.frac (231772249299233399592081187697281439780401) (320502045108680881356787557923280200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (320502045108680881356787557923280200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795115934483 : Int) * 320502045108680881356787557923280200000000 ≤ (231772249299233399592081187697281439780401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3572218997249031508873939290486892018176 rfl
  have hInt18 : (231772249299233399592081187697281439780401 : Int) * 1099511627776 < ((795115934483 : Int)+1) * 320502045108680881356787557923280200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316929826111431849847913618632793307981823 rfl
  have hBridge19 : (rdn (q11EdgeS000G036082E0LogArgument / pow2z q11EdgeS000G036082E0LogK)) = N3.frac (795115934483) 1099511627776 := root129_rdn_cert (795115934483 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G036082E0LogDown = N3.frac (795115934483) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795115934483 : Int) * 1099511627776 = (795115934483 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G036082E0LogArgument / pow2z q11EdgeS000G036082E0LogK)) = q11EdgeS000G036082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G036082E0LogUp_exact : rup (q11EdgeS000G036082E0LogArgument / pow2z q11EdgeS000G036082E0LogK) = q11EdgeS000G036082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G036082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G036082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G036082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082E0LogArgument = N3.frac (231772249299233399592081187697281439780401) (40062755638585110169598444740410025000000) := rfl
  have hInt10 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (320502045108680881356787557923280200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (231772249299233399592081187697281439780401 : Int) * 1 * (320502045108680881356787557923280200000000 : Int) = (231772249299233399592081187697281439780401 : Int) * 40062755638585110169598444740410025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082E0LogArgument / pow2z q11EdgeS000G036082E0LogK) = N3.frac (231772249299233399592081187697281439780401) (320502045108680881356787557923280200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (320502045108680881356787557923280200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795115934484 : Int)-1) * 320502045108680881356787557923280200000000 < (231772249299233399592081187697281439780401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3572218997249031508873939290486892018175 rfl
  have hInt18 : (231772249299233399592081187697281439780401 : Int) * 1099511627776 ≤ (795115934484 : Int) * 320502045108680881356787557923280200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 316929826111431849847913618632793307981824 rfl
  have hBridge19 : (rup (q11EdgeS000G036082E0LogArgument / pow2z q11EdgeS000G036082E0LogK)) = N3.frac (795115934484) 1099511627776 := root129_rup_cert (795115934484 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G036082E0LogUp = N3.frac (198778983621) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795115934484 : Int) * 274877906944 = (198778983621 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G036082E0LogArgument / pow2z q11EdgeS000G036082E0LogK)) = q11EdgeS000G036082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G036082E0LogY_exact : logCoordinate q11EdgeS000G036082E0LogDown = q11EdgeS000G036082E0LogY := by
  have hBridge1 : q11EdgeS000G036082E0LogDown = N3.frac (795115934483) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((795115934483 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-304395693293 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G036082E0LogDown - (1 : Rat)) = N3.frac (-304395693293) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((795115934483 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1894627562259 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G036082E0LogDown + (1 : Rat)) = N3.frac (1894627562259) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1894627562259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1894627562259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-304395693293 : Int) * 1099511627776 * (1894627562259 : Int) = (-304395693293 : Int) * 1099511627776 * (1894627562259 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G036082E0LogDown - (1 : Rat)) / (q11EdgeS000G036082E0LogDown + (1 : Rat))) = N3.frac (-304395693293) (1894627562259) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G036082E0LogDown = ((q11EdgeS000G036082E0LogDown - (1 : Rat)) / (q11EdgeS000G036082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G036082E0LogDown = N3.frac (-304395693293) (1894627562259) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G036082E0LogY = N3.frac (-304395693293) (1894627562259) := rfl
  have hInt23 : (1894627562259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1894627562259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-304395693293 : Int) * 1894627562259 = (-304395693293 : Int) * 1894627562259 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G036082E0LogDown = q11EdgeS000G036082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G036082E0LogH0 : Rat := ((77153776797423062650180814567494626547609022819748741345152733266766957254080929140081322077830997062367266752793033233375524 : Rat) / 76485301732535494262591849831751491358192237072955155079990265956498722438964842686727893888913407245602057405128651209089795)
def q11EdgeS000G036082E0LogH1 : Rat := ((7214532678668603057440161865763805929293945610767783426958691711583846000689688525706078179918960121 : Rat) / 21307391341378743059713499686354890849785316014513265347872698354110139536564058065880006308401869195)
def q11EdgeS000G036082E0LogH2 : Rat := ((1209506189325642989086941066582444637224948902110360443843500937602229357344 : Rat) / 5935845391082979382402533346651265463164152061107134393669003745123973456595)
def q11EdgeS000G036082E0LogH3 : Rat := ((48214758188587390660057439068707963679006905340045 : Rat) / 330723362070292136939494939390514537309403830082399)
def q11EdgeS000G036082E0LogH4 : Rat := ((1493320749601637972580316 : Rat) / 13161916532128763377671297)
def q11EdgeS000G036082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G036082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G036082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G036082E0LogP1 : Rat := ((92656738095326125183849 : Rat) / 3589613599671480921183081)
def q11EdgeS000G036082E0LogP2 : Rat := ((8585271114465859620517267391690850544050454801 : Rat) / 12885325794946446893746556080149917038028720652561)
def q11EdgeS000G036082E0LogP3 : Rat := ((795483217130431793797903220729157937268465522290541980340108189709049 : Rat) / 46253340709737501681058701402477393219460925151484164106511717494472520441)
def q11EdgeS000G036082E0LogP4 : Rat := ((73706880108881863282628820138223657969185655461538768695303164368768197771439069174943949601 : Rat) / 166031620841912283582183114439129019608716748165038431282124922239819269116083569344519529675858721)
def q11EdgeS000G036082E0LogP5 : Rat := ((6829439086072269559300580849447120181599299002578186002553698059430887729015948498325244233000716774402896315194249 : Rat) / 595989364149627228020196232455206426167731717451598611012911163297392642381544228727749822511013562952743304455547931499401)
def q11EdgeS000G036082E0LogP6 : Rat := ((632793548736181694875885856593922028355813516576709379852878335501477252223906804876265305319926005857207549637395021461206464107272484401 : Rat) / 2139371526811060455736480644325330421026796876670242640205982775159256766460304307153730126023570220865597045179970573577916215480087865275162834481)
theorem q11EdgeS000G036082E0LogH6_exact : hsum (q11EdgeS000G036082E0LogY ^ 2) 6 0 = q11EdgeS000G036082E0LogH6 := by
  have hBridge1 : q11EdgeS000G036082E0LogY = N3.frac (-304395693293) (1894627562259) := rfl
  have hInt2 : (1894627562259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894627562259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3589613599671480921183081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304395693293 : Int) * (-304395693293 : Int) * (3589613599671480921183081 : Int) = (92656738095326125183849 : Int) * 1894627562259 * 1894627562259 := rfl
  have hBridge6 : (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogY) = N3.frac (92656738095326125183849) (3589613599671480921183081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082E0LogY ^ 2) = (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogY) := pow_two q11EdgeS000G036082E0LogY
  have hBridge8 : (q11EdgeS000G036082E0LogY ^ 2) = N3.frac (92656738095326125183849) (3589613599671480921183081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G036082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G036082E0LogH5_exact : hsum (q11EdgeS000G036082E0LogY ^ 2) 5 1 = q11EdgeS000G036082E0LogH5 := by
  have hBridge1 : q11EdgeS000G036082E0LogY = N3.frac (-304395693293) (1894627562259) := rfl
  have hInt2 : (1894627562259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894627562259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3589613599671480921183081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304395693293 : Int) * (-304395693293 : Int) * (3589613599671480921183081 : Int) = (92656738095326125183849 : Int) * 1894627562259 * 1894627562259 := rfl
  have hBridge6 : (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogY) = N3.frac (92656738095326125183849) (3589613599671480921183081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082E0LogY ^ 2) = (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogY) := pow_two q11EdgeS000G036082E0LogY
  have hBridge8 : (q11EdgeS000G036082E0LogY ^ 2) = N3.frac (92656738095326125183849) (3589613599671480921183081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3589613599671480921183081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92656738095326125183849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3589613599671480921183081 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G036082E0LogY ^ 2) * q11EdgeS000G036082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G036082E0LogY ^ 2) * q11EdgeS000G036082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G036082E0LogY ^ 2) * q11EdgeS000G036082E0LogH6)) = q11EdgeS000G036082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082E0LogY ^ 2) 5 0 q11EdgeS000G036082E0LogH6 q11EdgeS000G036082E0LogH5 q11EdgeS000G036082E0LogH6_exact hBridge32
theorem q11EdgeS000G036082E0LogH4_exact : hsum (q11EdgeS000G036082E0LogY ^ 2) 4 2 = q11EdgeS000G036082E0LogH4 := by
  have hBridge1 : q11EdgeS000G036082E0LogY = N3.frac (-304395693293) (1894627562259) := rfl
  have hInt2 : (1894627562259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894627562259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3589613599671480921183081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304395693293 : Int) * (-304395693293 : Int) * (3589613599671480921183081 : Int) = (92656738095326125183849 : Int) * 1894627562259 * 1894627562259 := rfl
  have hBridge6 : (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogY) = N3.frac (92656738095326125183849) (3589613599671480921183081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082E0LogY ^ 2) = (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogY) := pow_two q11EdgeS000G036082E0LogY
  have hBridge8 : (q11EdgeS000G036082E0LogY ^ 2) = N3.frac (92656738095326125183849) (3589613599671480921183081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082E0LogH4 = N3.frac (1493320749601637972580316) (13161916532128763377671297) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3589613599671480921183081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39485749596386290133013891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92656738095326125183849 : Int) * (1 : Int) * (39485749596386290133013891 : Int) = (92656738095326125183849 : Int) * 3589613599671480921183081 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G036082E0LogY ^ 2) * q11EdgeS000G036082E0LogH5) = N3.frac (92656738095326125183849) (39485749596386290133013891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39485749596386290133013891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13161916532128763377671297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39485749596386290133013891 + (92656738095326125183849 : Int) * 9) * (13161916532128763377671297 : Int) = (1493320749601637972580316 : Int) * 9 * 39485749596386290133013891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G036082E0LogY ^ 2) * q11EdgeS000G036082E0LogH5)) = N3.frac (1493320749601637972580316) (13161916532128763377671297) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13161916532128763377671297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13161916532128763377671297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1493320749601637972580316 : Int) * 13161916532128763377671297 = (1493320749601637972580316 : Int) * 13161916532128763377671297 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G036082E0LogY ^ 2) * q11EdgeS000G036082E0LogH5)) = q11EdgeS000G036082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082E0LogY ^ 2) 4 1 q11EdgeS000G036082E0LogH5 q11EdgeS000G036082E0LogH4 q11EdgeS000G036082E0LogH5_exact hBridge32
theorem q11EdgeS000G036082E0LogH3_exact : hsum (q11EdgeS000G036082E0LogY ^ 2) 3 3 = q11EdgeS000G036082E0LogH3 := by
  have hBridge1 : q11EdgeS000G036082E0LogY = N3.frac (-304395693293) (1894627562259) := rfl
  have hInt2 : (1894627562259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894627562259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3589613599671480921183081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304395693293 : Int) * (-304395693293 : Int) * (3589613599671480921183081 : Int) = (92656738095326125183849 : Int) * 1894627562259 * 1894627562259 := rfl
  have hBridge6 : (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogY) = N3.frac (92656738095326125183849) (3589613599671480921183081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082E0LogY ^ 2) = (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogY) := pow_two q11EdgeS000G036082E0LogY
  have hBridge8 : (q11EdgeS000G036082E0LogY ^ 2) = N3.frac (92656738095326125183849) (3589613599671480921183081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082E0LogH3 = N3.frac (48214758188587390660057439068707963679006905340045) (330723362070292136939494939390514537309403830082399) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082E0LogH4 = N3.frac (1493320749601637972580316) (13161916532128763377671297) := rfl
  have hInt19 : (3589613599671480921183081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13161916532128763377671297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47246194581470305277070705627216362472771975726057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92656738095326125183849 : Int) * (1493320749601637972580316 : Int) * (47246194581470305277070705627216362472771975726057 : Int) = (138366229588155054712390491641657315176418516284 : Int) * 3589613599671480921183081 * 13161916532128763377671297 := rfl
  have hBridge23 : ((q11EdgeS000G036082E0LogY ^ 2) * q11EdgeS000G036082E0LogH4) = N3.frac (138366229588155054712390491641657315176418516284) (47246194581470305277070705627216362472771975726057) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47246194581470305277070705627216362472771975726057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (330723362070292136939494939390514537309403830082399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47246194581470305277070705627216362472771975726057 + (138366229588155054712390491641657315176418516284 : Int) * 7) * (330723362070292136939494939390514537309403830082399 : Int) = (48214758188587390660057439068707963679006905340045 : Int) * 7 * 47246194581470305277070705627216362472771975726057 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G036082E0LogY ^ 2) * q11EdgeS000G036082E0LogH4)) = N3.frac (48214758188587390660057439068707963679006905340045) (330723362070292136939494939390514537309403830082399) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (330723362070292136939494939390514537309403830082399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (330723362070292136939494939390514537309403830082399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48214758188587390660057439068707963679006905340045 : Int) * 330723362070292136939494939390514537309403830082399 = (48214758188587390660057439068707963679006905340045 : Int) * 330723362070292136939494939390514537309403830082399 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G036082E0LogY ^ 2) * q11EdgeS000G036082E0LogH4)) = q11EdgeS000G036082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082E0LogY ^ 2) 3 2 q11EdgeS000G036082E0LogH4 q11EdgeS000G036082E0LogH3 q11EdgeS000G036082E0LogH4_exact hBridge32
theorem q11EdgeS000G036082E0LogH2_exact : hsum (q11EdgeS000G036082E0LogY ^ 2) 2 4 = q11EdgeS000G036082E0LogH2 := by
  have hBridge1 : q11EdgeS000G036082E0LogY = N3.frac (-304395693293) (1894627562259) := rfl
  have hInt2 : (1894627562259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894627562259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3589613599671480921183081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304395693293 : Int) * (-304395693293 : Int) * (3589613599671480921183081 : Int) = (92656738095326125183849 : Int) * 1894627562259 * 1894627562259 := rfl
  have hBridge6 : (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogY) = N3.frac (92656738095326125183849) (3589613599671480921183081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082E0LogY ^ 2) = (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogY) := pow_two q11EdgeS000G036082E0LogY
  have hBridge8 : (q11EdgeS000G036082E0LogY ^ 2) = N3.frac (92656738095326125183849) (3589613599671480921183081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082E0LogH2 = N3.frac (1209506189325642989086941066582444637224948902110360443843500937602229357344) (5935845391082979382402533346651265463164152061107134393669003745123973456595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082E0LogH3 = N3.frac (48214758188587390660057439068707963679006905340045) (330723362070292136939494939390514537309403830082399) := rfl
  have hInt19 : (3589613599671480921183081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (330723362070292136939494939390514537309403830082399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1187169078216595876480506669330253092632830412221426878733800749024794691319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92656738095326125183849 : Int) * (48214758188587390660057439068707963679006905340045 : Int) * (1187169078216595876480506669330253092632830412221426878733800749024794691319 : Int) = (4467422221809422521286879450438308918423697977786713021940037715486933205 : Int) * 3589613599671480921183081 * 330723362070292136939494939390514537309403830082399 := rfl
  have hBridge23 : ((q11EdgeS000G036082E0LogY ^ 2) * q11EdgeS000G036082E0LogH3) = N3.frac (4467422221809422521286879450438308918423697977786713021940037715486933205) (1187169078216595876480506669330253092632830412221426878733800749024794691319) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1187169078216595876480506669330253092632830412221426878733800749024794691319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5935845391082979382402533346651265463164152061107134393669003745123973456595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1187169078216595876480506669330253092632830412221426878733800749024794691319 + (4467422221809422521286879450438308918423697977786713021940037715486933205 : Int) * 5) * (5935845391082979382402533346651265463164152061107134393669003745123973456595 : Int) = (1209506189325642989086941066582444637224948902110360443843500937602229357344 : Int) * 5 * 1187169078216595876480506669330253092632830412221426878733800749024794691319 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G036082E0LogY ^ 2) * q11EdgeS000G036082E0LogH3)) = N3.frac (1209506189325642989086941066582444637224948902110360443843500937602229357344) (5935845391082979382402533346651265463164152061107134393669003745123973456595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5935845391082979382402533346651265463164152061107134393669003745123973456595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5935845391082979382402533346651265463164152061107134393669003745123973456595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1209506189325642989086941066582444637224948902110360443843500937602229357344 : Int) * 5935845391082979382402533346651265463164152061107134393669003745123973456595 = (1209506189325642989086941066582444637224948902110360443843500937602229357344 : Int) * 5935845391082979382402533346651265463164152061107134393669003745123973456595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G036082E0LogY ^ 2) * q11EdgeS000G036082E0LogH3)) = q11EdgeS000G036082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082E0LogY ^ 2) 2 3 q11EdgeS000G036082E0LogH3 q11EdgeS000G036082E0LogH2 q11EdgeS000G036082E0LogH3_exact hBridge32
theorem q11EdgeS000G036082E0LogH1_exact : hsum (q11EdgeS000G036082E0LogY ^ 2) 1 5 = q11EdgeS000G036082E0LogH1 := by
  have hBridge1 : q11EdgeS000G036082E0LogY = N3.frac (-304395693293) (1894627562259) := rfl
  have hInt2 : (1894627562259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894627562259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3589613599671480921183081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304395693293 : Int) * (-304395693293 : Int) * (3589613599671480921183081 : Int) = (92656738095326125183849 : Int) * 1894627562259 * 1894627562259 := rfl
  have hBridge6 : (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogY) = N3.frac (92656738095326125183849) (3589613599671480921183081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082E0LogY ^ 2) = (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogY) := pow_two q11EdgeS000G036082E0LogY
  have hBridge8 : (q11EdgeS000G036082E0LogY ^ 2) = N3.frac (92656738095326125183849) (3589613599671480921183081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082E0LogH1 = N3.frac (7214532678668603057440161865763805929293945610767783426958691711583846000689688525706078179918960121) (21307391341378743059713499686354890849785316014513265347872698354110139536564058065880006308401869195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082E0LogH2 = N3.frac (1209506189325642989086941066582444637224948902110360443843500937602229357344) (5935845391082979382402533346651265463164152061107134393669003745123973456595) := rfl
  have hInt19 : (3589613599671480921183081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5935845391082979382402533346651265463164152061107134393669003745123973456595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21307391341378743059713499686354890849785316014513265347872698354110139536564058065880006308401869195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92656738095326125183849 : Int) * (1209506189325642989086941066582444637224948902110360443843500937602229357344 : Int) * (21307391341378743059713499686354890849785316014513265347872698354110139536564058065880006308401869195 : Int) = (112068898209022037535661970312175646032173605930028311001125593547132821835002503746076077118337056 : Int) * 3589613599671480921183081 * 5935845391082979382402533346651265463164152061107134393669003745123973456595 := rfl
  have hBridge23 : ((q11EdgeS000G036082E0LogY ^ 2) * q11EdgeS000G036082E0LogH2) = N3.frac (112068898209022037535661970312175646032173605930028311001125593547132821835002503746076077118337056) (21307391341378743059713499686354890849785316014513265347872698354110139536564058065880006308401869195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21307391341378743059713499686354890849785316014513265347872698354110139536564058065880006308401869195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21307391341378743059713499686354890849785316014513265347872698354110139536564058065880006308401869195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21307391341378743059713499686354890849785316014513265347872698354110139536564058065880006308401869195 + (112068898209022037535661970312175646032173605930028311001125593547132821835002503746076077118337056 : Int) * 3) * (21307391341378743059713499686354890849785316014513265347872698354110139536564058065880006308401869195 : Int) = (7214532678668603057440161865763805929293945610767783426958691711583846000689688525706078179918960121 : Int) * 3 * 21307391341378743059713499686354890849785316014513265347872698354110139536564058065880006308401869195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G036082E0LogY ^ 2) * q11EdgeS000G036082E0LogH2)) = N3.frac (7214532678668603057440161865763805929293945610767783426958691711583846000689688525706078179918960121) (21307391341378743059713499686354890849785316014513265347872698354110139536564058065880006308401869195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21307391341378743059713499686354890849785316014513265347872698354110139536564058065880006308401869195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21307391341378743059713499686354890849785316014513265347872698354110139536564058065880006308401869195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7214532678668603057440161865763805929293945610767783426958691711583846000689688525706078179918960121 : Int) * 21307391341378743059713499686354890849785316014513265347872698354110139536564058065880006308401869195 = (7214532678668603057440161865763805929293945610767783426958691711583846000689688525706078179918960121 : Int) * 21307391341378743059713499686354890849785316014513265347872698354110139536564058065880006308401869195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G036082E0LogY ^ 2) * q11EdgeS000G036082E0LogH2)) = q11EdgeS000G036082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082E0LogY ^ 2) 1 4 q11EdgeS000G036082E0LogH2 q11EdgeS000G036082E0LogH1 q11EdgeS000G036082E0LogH2_exact hBridge32
theorem q11EdgeS000G036082E0LogH0_exact : hsum (q11EdgeS000G036082E0LogY ^ 2) 0 6 = q11EdgeS000G036082E0LogH0 := by
  have hBridge1 : q11EdgeS000G036082E0LogY = N3.frac (-304395693293) (1894627562259) := rfl
  have hInt2 : (1894627562259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894627562259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3589613599671480921183081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304395693293 : Int) * (-304395693293 : Int) * (3589613599671480921183081 : Int) = (92656738095326125183849 : Int) * 1894627562259 * 1894627562259 := rfl
  have hBridge6 : (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogY) = N3.frac (92656738095326125183849) (3589613599671480921183081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082E0LogY ^ 2) = (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogY) := pow_two q11EdgeS000G036082E0LogY
  have hBridge8 : (q11EdgeS000G036082E0LogY ^ 2) = N3.frac (92656738095326125183849) (3589613599671480921183081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082E0LogH0 = N3.frac (77153776797423062650180814567494626547609022819748741345152733266766957254080929140081322077830997062367266752793033233375524) (76485301732535494262591849831751491358192237072955155079990265956498722438964842686727893888913407245602057405128651209089795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082E0LogH1 = N3.frac (7214532678668603057440161865763805929293945610767783426958691711583846000689688525706078179918960121) (21307391341378743059713499686354890849785316014513265347872698354110139536564058065880006308401869195) := rfl
  have hInt19 : (3589613599671480921183081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21307391341378743059713499686354890849785316014513265347872698354110139536564058065880006308401869195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76485301732535494262591849831751491358192237072955155079990265956498722438964842686727893888913407245602057405128651209089795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92656738095326125183849 : Int) * (7214532678668603057440161865763805929293945610767783426958691711583846000689688525706078179918960121 : Int) * (76485301732535494262591849831751491358192237072955155079990265956498722438964842686727893888913407245602057405128651209089795 : Int) = (668475064887568387588964735743135189416785746793586265162467310268234815116086453353428188917589816765209347664382024285729 : Int) * 3589613599671480921183081 * 21307391341378743059713499686354890849785316014513265347872698354110139536564058065880006308401869195 := rfl
  have hBridge23 : ((q11EdgeS000G036082E0LogY ^ 2) * q11EdgeS000G036082E0LogH1) = N3.frac (668475064887568387588964735743135189416785746793586265162467310268234815116086453353428188917589816765209347664382024285729) (76485301732535494262591849831751491358192237072955155079990265956498722438964842686727893888913407245602057405128651209089795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76485301732535494262591849831751491358192237072955155079990265956498722438964842686727893888913407245602057405128651209089795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (76485301732535494262591849831751491358192237072955155079990265956498722438964842686727893888913407245602057405128651209089795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 76485301732535494262591849831751491358192237072955155079990265956498722438964842686727893888913407245602057405128651209089795 + (668475064887568387588964735743135189416785746793586265162467310268234815116086453353428188917589816765209347664382024285729 : Int) * 1) * (76485301732535494262591849831751491358192237072955155079990265956498722438964842686727893888913407245602057405128651209089795 : Int) = (77153776797423062650180814567494626547609022819748741345152733266766957254080929140081322077830997062367266752793033233375524 : Int) * 1 * 76485301732535494262591849831751491358192237072955155079990265956498722438964842686727893888913407245602057405128651209089795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G036082E0LogY ^ 2) * q11EdgeS000G036082E0LogH1)) = N3.frac (77153776797423062650180814567494626547609022819748741345152733266766957254080929140081322077830997062367266752793033233375524) (76485301732535494262591849831751491358192237072955155079990265956498722438964842686727893888913407245602057405128651209089795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (76485301732535494262591849831751491358192237072955155079990265956498722438964842686727893888913407245602057405128651209089795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76485301732535494262591849831751491358192237072955155079990265956498722438964842686727893888913407245602057405128651209089795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77153776797423062650180814567494626547609022819748741345152733266766957254080929140081322077830997062367266752793033233375524 : Int) * 76485301732535494262591849831751491358192237072955155079990265956498722438964842686727893888913407245602057405128651209089795 = (77153776797423062650180814567494626547609022819748741345152733266766957254080929140081322077830997062367266752793033233375524 : Int) * 76485301732535494262591849831751491358192237072955155079990265956498722438964842686727893888913407245602057405128651209089795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G036082E0LogY ^ 2) * q11EdgeS000G036082E0LogH1)) = q11EdgeS000G036082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082E0LogY ^ 2) 0 5 q11EdgeS000G036082E0LogH1 q11EdgeS000G036082E0LogH0 q11EdgeS000G036082E0LogH1_exact hBridge32
theorem q11EdgeS000G036082E0LogP0_exact : (q11EdgeS000G036082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G036082E0LogP0 := by
  have hBridge1 : q11EdgeS000G036082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G036082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G036082E0LogP1_exact : (q11EdgeS000G036082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G036082E0LogP1 := by
  have hBridge1 : q11EdgeS000G036082E0LogP1 = N3.frac (92656738095326125183849) (3589613599671480921183081) := rfl
  have hBridge2 : q11EdgeS000G036082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G036082E0LogY = N3.frac (-304395693293) (1894627562259) := rfl
  have hInt4 : (1894627562259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894627562259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3589613599671480921183081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304395693293 : Int) * (-304395693293 : Int) * (3589613599671480921183081 : Int) = (92656738095326125183849 : Int) * 1894627562259 * 1894627562259 := rfl
  have hBridge8 : (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogY) = N3.frac (92656738095326125183849) (3589613599671480921183081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082E0LogY ^ 2) = (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogY) := pow_two q11EdgeS000G036082E0LogY
  have hBridge10 : (q11EdgeS000G036082E0LogY ^ 2) = N3.frac (92656738095326125183849) (3589613599671480921183081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3589613599671480921183081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3589613599671480921183081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (92656738095326125183849 : Int) * (3589613599671480921183081 : Int) = (92656738095326125183849 : Int) * 1 * 3589613599671480921183081 := rfl
  have hBridge15 : (q11EdgeS000G036082E0LogP0 * (q11EdgeS000G036082E0LogY ^ 2)) = N3.frac (92656738095326125183849) (3589613599671480921183081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3589613599671480921183081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3589613599671480921183081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92656738095326125183849 : Int) * 3589613599671480921183081 = (92656738095326125183849 : Int) * 3589613599671480921183081 := rfl
  have hBridge19 : (q11EdgeS000G036082E0LogP0 * (q11EdgeS000G036082E0LogY ^ 2)) = q11EdgeS000G036082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082E0LogY ^ 2) 0 q11EdgeS000G036082E0LogP0 q11EdgeS000G036082E0LogP1 q11EdgeS000G036082E0LogP0_exact hBridge19
theorem q11EdgeS000G036082E0LogP2_exact : (q11EdgeS000G036082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G036082E0LogP2 := by
  have hBridge1 : q11EdgeS000G036082E0LogP2 = N3.frac (8585271114465859620517267391690850544050454801) (12885325794946446893746556080149917038028720652561) := rfl
  have hBridge2 : q11EdgeS000G036082E0LogP1 = N3.frac (92656738095326125183849) (3589613599671480921183081) := rfl
  have hBridge3 : q11EdgeS000G036082E0LogY = N3.frac (-304395693293) (1894627562259) := rfl
  have hInt4 : (1894627562259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894627562259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3589613599671480921183081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304395693293 : Int) * (-304395693293 : Int) * (3589613599671480921183081 : Int) = (92656738095326125183849 : Int) * 1894627562259 * 1894627562259 := rfl
  have hBridge8 : (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogY) = N3.frac (92656738095326125183849) (3589613599671480921183081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082E0LogY ^ 2) = (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogY) := pow_two q11EdgeS000G036082E0LogY
  have hBridge10 : (q11EdgeS000G036082E0LogY ^ 2) = N3.frac (92656738095326125183849) (3589613599671480921183081) := hBridge9.trans hBridge8
  have hInt11 : (3589613599671480921183081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3589613599671480921183081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12885325794946446893746556080149917038028720652561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92656738095326125183849 : Int) * (92656738095326125183849 : Int) * (12885325794946446893746556080149917038028720652561 : Int) = (8585271114465859620517267391690850544050454801 : Int) * 3589613599671480921183081 * 3589613599671480921183081 := rfl
  have hBridge15 : (q11EdgeS000G036082E0LogP1 * (q11EdgeS000G036082E0LogY ^ 2)) = N3.frac (8585271114465859620517267391690850544050454801) (12885325794946446893746556080149917038028720652561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12885325794946446893746556080149917038028720652561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12885325794946446893746556080149917038028720652561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8585271114465859620517267391690850544050454801 : Int) * 12885325794946446893746556080149917038028720652561 = (8585271114465859620517267391690850544050454801 : Int) * 12885325794946446893746556080149917038028720652561 := rfl
  have hBridge19 : (q11EdgeS000G036082E0LogP1 * (q11EdgeS000G036082E0LogY ^ 2)) = q11EdgeS000G036082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082E0LogY ^ 2) 1 q11EdgeS000G036082E0LogP1 q11EdgeS000G036082E0LogP2 q11EdgeS000G036082E0LogP1_exact hBridge19
theorem q11EdgeS000G036082E0LogP3_exact : (q11EdgeS000G036082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G036082E0LogP3 := by
  have hBridge1 : q11EdgeS000G036082E0LogP3 = N3.frac (795483217130431793797903220729157937268465522290541980340108189709049) (46253340709737501681058701402477393219460925151484164106511717494472520441) := rfl
  have hBridge2 : q11EdgeS000G036082E0LogP2 = N3.frac (8585271114465859620517267391690850544050454801) (12885325794946446893746556080149917038028720652561) := rfl
  have hBridge3 : q11EdgeS000G036082E0LogY = N3.frac (-304395693293) (1894627562259) := rfl
  have hInt4 : (1894627562259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894627562259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3589613599671480921183081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304395693293 : Int) * (-304395693293 : Int) * (3589613599671480921183081 : Int) = (92656738095326125183849 : Int) * 1894627562259 * 1894627562259 := rfl
  have hBridge8 : (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogY) = N3.frac (92656738095326125183849) (3589613599671480921183081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082E0LogY ^ 2) = (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogY) := pow_two q11EdgeS000G036082E0LogY
  have hBridge10 : (q11EdgeS000G036082E0LogY ^ 2) = N3.frac (92656738095326125183849) (3589613599671480921183081) := hBridge9.trans hBridge8
  have hInt11 : (12885325794946446893746556080149917038028720652561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3589613599671480921183081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46253340709737501681058701402477393219460925151484164106511717494472520441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8585271114465859620517267391690850544050454801 : Int) * (92656738095326125183849 : Int) * (46253340709737501681058701402477393219460925151484164106511717494472520441 : Int) = (795483217130431793797903220729157937268465522290541980340108189709049 : Int) * 12885325794946446893746556080149917038028720652561 * 3589613599671480921183081 := rfl
  have hBridge15 : (q11EdgeS000G036082E0LogP2 * (q11EdgeS000G036082E0LogY ^ 2)) = N3.frac (795483217130431793797903220729157937268465522290541980340108189709049) (46253340709737501681058701402477393219460925151484164106511717494472520441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46253340709737501681058701402477393219460925151484164106511717494472520441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46253340709737501681058701402477393219460925151484164106511717494472520441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (795483217130431793797903220729157937268465522290541980340108189709049 : Int) * 46253340709737501681058701402477393219460925151484164106511717494472520441 = (795483217130431793797903220729157937268465522290541980340108189709049 : Int) * 46253340709737501681058701402477393219460925151484164106511717494472520441 := rfl
  have hBridge19 : (q11EdgeS000G036082E0LogP2 * (q11EdgeS000G036082E0LogY ^ 2)) = q11EdgeS000G036082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082E0LogY ^ 2) 2 q11EdgeS000G036082E0LogP2 q11EdgeS000G036082E0LogP3 q11EdgeS000G036082E0LogP2_exact hBridge19
theorem q11EdgeS000G036082E0LogP4_exact : (q11EdgeS000G036082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G036082E0LogP4 := by
  have hBridge1 : q11EdgeS000G036082E0LogP4 = N3.frac (73706880108881863282628820138223657969185655461538768695303164368768197771439069174943949601) (166031620841912283582183114439129019608716748165038431282124922239819269116083569344519529675858721) := rfl
  have hBridge2 : q11EdgeS000G036082E0LogP3 = N3.frac (795483217130431793797903220729157937268465522290541980340108189709049) (46253340709737501681058701402477393219460925151484164106511717494472520441) := rfl
  have hBridge3 : q11EdgeS000G036082E0LogY = N3.frac (-304395693293) (1894627562259) := rfl
  have hInt4 : (1894627562259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894627562259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3589613599671480921183081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304395693293 : Int) * (-304395693293 : Int) * (3589613599671480921183081 : Int) = (92656738095326125183849 : Int) * 1894627562259 * 1894627562259 := rfl
  have hBridge8 : (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogY) = N3.frac (92656738095326125183849) (3589613599671480921183081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082E0LogY ^ 2) = (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogY) := pow_two q11EdgeS000G036082E0LogY
  have hBridge10 : (q11EdgeS000G036082E0LogY ^ 2) = N3.frac (92656738095326125183849) (3589613599671480921183081) := hBridge9.trans hBridge8
  have hInt11 : (46253340709737501681058701402477393219460925151484164106511717494472520441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3589613599671480921183081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (166031620841912283582183114439129019608716748165038431282124922239819269116083569344519529675858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (795483217130431793797903220729157937268465522290541980340108189709049 : Int) * (92656738095326125183849 : Int) * (166031620841912283582183114439129019608716748165038431282124922239819269116083569344519529675858721 : Int) = (73706880108881863282628820138223657969185655461538768695303164368768197771439069174943949601 : Int) * 46253340709737501681058701402477393219460925151484164106511717494472520441 * 3589613599671480921183081 := rfl
  have hBridge15 : (q11EdgeS000G036082E0LogP3 * (q11EdgeS000G036082E0LogY ^ 2)) = N3.frac (73706880108881863282628820138223657969185655461538768695303164368768197771439069174943949601) (166031620841912283582183114439129019608716748165038431282124922239819269116083569344519529675858721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (166031620841912283582183114439129019608716748165038431282124922239819269116083569344519529675858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (166031620841912283582183114439129019608716748165038431282124922239819269116083569344519529675858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73706880108881863282628820138223657969185655461538768695303164368768197771439069174943949601 : Int) * 166031620841912283582183114439129019608716748165038431282124922239819269116083569344519529675858721 = (73706880108881863282628820138223657969185655461538768695303164368768197771439069174943949601 : Int) * 166031620841912283582183114439129019608716748165038431282124922239819269116083569344519529675858721 := rfl
  have hBridge19 : (q11EdgeS000G036082E0LogP3 * (q11EdgeS000G036082E0LogY ^ 2)) = q11EdgeS000G036082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082E0LogY ^ 2) 3 q11EdgeS000G036082E0LogP3 q11EdgeS000G036082E0LogP4 q11EdgeS000G036082E0LogP3_exact hBridge19
theorem q11EdgeS000G036082E0LogP5_exact : (q11EdgeS000G036082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G036082E0LogP5 := by
  have hBridge1 : q11EdgeS000G036082E0LogP5 = N3.frac (6829439086072269559300580849447120181599299002578186002553698059430887729015948498325244233000716774402896315194249) (595989364149627228020196232455206426167731717451598611012911163297392642381544228727749822511013562952743304455547931499401) := rfl
  have hBridge2 : q11EdgeS000G036082E0LogP4 = N3.frac (73706880108881863282628820138223657969185655461538768695303164368768197771439069174943949601) (166031620841912283582183114439129019608716748165038431282124922239819269116083569344519529675858721) := rfl
  have hBridge3 : q11EdgeS000G036082E0LogY = N3.frac (-304395693293) (1894627562259) := rfl
  have hInt4 : (1894627562259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894627562259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3589613599671480921183081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304395693293 : Int) * (-304395693293 : Int) * (3589613599671480921183081 : Int) = (92656738095326125183849 : Int) * 1894627562259 * 1894627562259 := rfl
  have hBridge8 : (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogY) = N3.frac (92656738095326125183849) (3589613599671480921183081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082E0LogY ^ 2) = (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogY) := pow_two q11EdgeS000G036082E0LogY
  have hBridge10 : (q11EdgeS000G036082E0LogY ^ 2) = N3.frac (92656738095326125183849) (3589613599671480921183081) := hBridge9.trans hBridge8
  have hInt11 : (166031620841912283582183114439129019608716748165038431282124922239819269116083569344519529675858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3589613599671480921183081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (595989364149627228020196232455206426167731717451598611012911163297392642381544228727749822511013562952743304455547931499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73706880108881863282628820138223657969185655461538768695303164368768197771439069174943949601 : Int) * (92656738095326125183849 : Int) * (595989364149627228020196232455206426167731717451598611012911163297392642381544228727749822511013562952743304455547931499401 : Int) = (6829439086072269559300580849447120181599299002578186002553698059430887729015948498325244233000716774402896315194249 : Int) * 166031620841912283582183114439129019608716748165038431282124922239819269116083569344519529675858721 * 3589613599671480921183081 := rfl
  have hBridge15 : (q11EdgeS000G036082E0LogP4 * (q11EdgeS000G036082E0LogY ^ 2)) = N3.frac (6829439086072269559300580849447120181599299002578186002553698059430887729015948498325244233000716774402896315194249) (595989364149627228020196232455206426167731717451598611012911163297392642381544228727749822511013562952743304455547931499401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (595989364149627228020196232455206426167731717451598611012911163297392642381544228727749822511013562952743304455547931499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (595989364149627228020196232455206426167731717451598611012911163297392642381544228727749822511013562952743304455547931499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6829439086072269559300580849447120181599299002578186002553698059430887729015948498325244233000716774402896315194249 : Int) * 595989364149627228020196232455206426167731717451598611012911163297392642381544228727749822511013562952743304455547931499401 = (6829439086072269559300580849447120181599299002578186002553698059430887729015948498325244233000716774402896315194249 : Int) * 595989364149627228020196232455206426167731717451598611012911163297392642381544228727749822511013562952743304455547931499401 := rfl
  have hBridge19 : (q11EdgeS000G036082E0LogP4 * (q11EdgeS000G036082E0LogY ^ 2)) = q11EdgeS000G036082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082E0LogY ^ 2) 4 q11EdgeS000G036082E0LogP4 q11EdgeS000G036082E0LogP5 q11EdgeS000G036082E0LogP4_exact hBridge19
theorem q11EdgeS000G036082E0LogP6_exact : (q11EdgeS000G036082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G036082E0LogP6 := by
  have hBridge1 : q11EdgeS000G036082E0LogP6 = N3.frac (632793548736181694875885856593922028355813516576709379852878335501477252223906804876265305319926005857207549637395021461206464107272484401) (2139371526811060455736480644325330421026796876670242640205982775159256766460304307153730126023570220865597045179970573577916215480087865275162834481) := rfl
  have hBridge2 : q11EdgeS000G036082E0LogP5 = N3.frac (6829439086072269559300580849447120181599299002578186002553698059430887729015948498325244233000716774402896315194249) (595989364149627228020196232455206426167731717451598611012911163297392642381544228727749822511013562952743304455547931499401) := rfl
  have hBridge3 : q11EdgeS000G036082E0LogY = N3.frac (-304395693293) (1894627562259) := rfl
  have hInt4 : (1894627562259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894627562259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3589613599671480921183081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304395693293 : Int) * (-304395693293 : Int) * (3589613599671480921183081 : Int) = (92656738095326125183849 : Int) * 1894627562259 * 1894627562259 := rfl
  have hBridge8 : (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogY) = N3.frac (92656738095326125183849) (3589613599671480921183081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082E0LogY ^ 2) = (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogY) := pow_two q11EdgeS000G036082E0LogY
  have hBridge10 : (q11EdgeS000G036082E0LogY ^ 2) = N3.frac (92656738095326125183849) (3589613599671480921183081) := hBridge9.trans hBridge8
  have hInt11 : (595989364149627228020196232455206426167731717451598611012911163297392642381544228727749822511013562952743304455547931499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3589613599671480921183081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2139371526811060455736480644325330421026796876670242640205982775159256766460304307153730126023570220865597045179970573577916215480087865275162834481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6829439086072269559300580849447120181599299002578186002553698059430887729015948498325244233000716774402896315194249 : Int) * (92656738095326125183849 : Int) * (2139371526811060455736480644325330421026796876670242640205982775159256766460304307153730126023570220865597045179970573577916215480087865275162834481 : Int) = (632793548736181694875885856593922028355813516576709379852878335501477252223906804876265305319926005857207549637395021461206464107272484401 : Int) * 595989364149627228020196232455206426167731717451598611012911163297392642381544228727749822511013562952743304455547931499401 * 3589613599671480921183081 := rfl
  have hBridge15 : (q11EdgeS000G036082E0LogP5 * (q11EdgeS000G036082E0LogY ^ 2)) = N3.frac (632793548736181694875885856593922028355813516576709379852878335501477252223906804876265305319926005857207549637395021461206464107272484401) (2139371526811060455736480644325330421026796876670242640205982775159256766460304307153730126023570220865597045179970573577916215480087865275162834481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2139371526811060455736480644325330421026796876670242640205982775159256766460304307153730126023570220865597045179970573577916215480087865275162834481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2139371526811060455736480644325330421026796876670242640205982775159256766460304307153730126023570220865597045179970573577916215480087865275162834481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (632793548736181694875885856593922028355813516576709379852878335501477252223906804876265305319926005857207549637395021461206464107272484401 : Int) * 2139371526811060455736480644325330421026796876670242640205982775159256766460304307153730126023570220865597045179970573577916215480087865275162834481 = (632793548736181694875885856593922028355813516576709379852878335501477252223906804876265305319926005857207549637395021461206464107272484401 : Int) * 2139371526811060455736480644325330421026796876670242640205982775159256766460304307153730126023570220865597045179970573577916215480087865275162834481 := rfl
  have hBridge19 : (q11EdgeS000G036082E0LogP5 * (q11EdgeS000G036082E0LogY ^ 2)) = q11EdgeS000G036082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082E0LogY ^ 2) 5 q11EdgeS000G036082E0LogP5 q11EdgeS000G036082E0LogP6 q11EdgeS000G036082E0LogP5_exact hBridge19
def q11EdgeS000G036082E0LogPositive : QI := ⟨((1929981654953 : Rat) / 1099511627776), ((964990827585 : Rat) / 549755813888)⟩
theorem q11EdgeS000G036082E0LogPositive_exact : logPos q11EdgeS000G036082E0LogArgument q11EdgeS000G036082E0LogK = q11EdgeS000G036082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G036082E0LogArgument q11EdgeS000G036082E0LogK q11EdgeS000G036082E0LogDown q11EdgeS000G036082E0LogUp q11EdgeS000G036082E0LogY q11EdgeS000G036082E0LogH0 q11EdgeS000G036082E0LogP6 q11EdgeS000G036082E0LogPositive
    q11EdgeS000G036082E0LogDown_exact q11EdgeS000G036082E0LogUp_exact q11EdgeS000G036082E0LogY_exact q11EdgeS000G036082E0LogH0_exact q11EdgeS000G036082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082E0LogDown = N3.frac (795115934483) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G036082E0LogUp = N3.frac (198778983621) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G036082E0LogY = N3.frac (-304395693293) (1894627562259) := rfl
  have hBridge7 : q11EdgeS000G036082E0LogH0 = N3.frac (77153776797423062650180814567494626547609022819748741345152733266766957254080929140081322077830997062367266752793033233375524) (76485301732535494262591849831751491358192237072955155079990265956498722438964842686727893888913407245602057405128651209089795) := rfl
  have hBridge8 : q11EdgeS000G036082E0LogP6 = N3.frac (632793548736181694875885856593922028355813516576709379852878335501477252223906804876265305319926005857207549637395021461206464107272484401) (2139371526811060455736480644325330421026796876670242640205982775159256766460304307153730126023570220865597045179970573577916215480087865275162834481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (795115934483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 795115934482 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G036082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1894627562259 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1894627562258 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-304395693293 : Int) * 1 < (0 : Int) * 1894627562259 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304395693292 rfl
  have hBridge16 : q11EdgeS000G036082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G036082E0LogY) = N3.frac (304395693293) (1894627562259) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-304395693293) (1894627562259))
  have hInt18 : (1894627562259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (76485301732535494262591849831751491358192237072955155079990265956498722438964842686727893888913407245602057405128651209089795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (144911160770157792721926077261812727368259463114630831006429257738610251433383822814960693612009232116076733720273875604554471203084046905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-304395693293 : Int) * (77153776797423062650180814567494626547609022819748741345152733266766957254080929140081322077830997062367266752793033233375524 : Int) * (144911160770157792721926077261812727368259463114630831006429257738610251433383822814960693612009232116076733720273875604554471203084046905 : Int) = (-23485277378424970371229162982080000790011571572719675893821899647711432670020059979124660348281393656484730523005904195213732094597160532 : Int) * 1894627562259 * 76485301732535494262591849831751491358192237072955155079990265956498722438964842686727893888913407245602057405128651209089795 := rfl
  have hBridge22 : (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogH0) = N3.frac (-23485277378424970371229162982080000790011571572719675893821899647711432670020059979124660348281393656484730523005904195213732094597160532) (144911160770157792721926077261812727368259463114630831006429257738610251433383822814960693612009232116076733720273875604554471203084046905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (144911160770157792721926077261812727368259463114630831006429257738610251433383822814960693612009232116076733720273875604554471203084046905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144911160770157792721926077261812727368259463114630831006429257738610251433383822814960693612009232116076733720273875604554471203084046905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-23485277378424970371229162982080000790011571572719675893821899647711432670020059979124660348281393656484730523005904195213732094597160532 : Int) * (144911160770157792721926077261812727368259463114630831006429257738610251433383822814960693612009232116076733720273875604554471203084046905 : Int) = (-46970554756849940742458325964160001580023143145439351787643799295422865340040119958249320696562787312969461046011808390427464189194321064 : Int) * 1 * 144911160770157792721926077261812727368259463114630831006429257738610251433383822814960693612009232116076733720273875604554471203084046905 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogH0)) = N3.frac (-46970554756849940742458325964160001580023143145439351787643799295422865340040119958249320696562787312969461046011808390427464189194321064) (144911160770157792721926077261812727368259463114630831006429257738610251433383822814960693612009232116076733720273875604554471203084046905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1894627562259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2139371526811060455736480644325330421026796876670242640205982775159256766460304307153730126023570220865597045179970573577916215480087865275162834481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4053312260608354331330681895654038397314694282160896882419497166927326347936937221753989683426805704734492346587921133751281394931985831541408977352013739452579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (304395693293 : Int) * (632793548736181694875885856593922028355813516576709379852878335501477252223906804876265305319926005857207549637395021461206464107272484401 : Int) * (4053312260608354331330681895654038397314694282160896882419497166927326347936937221753989683426805704734492346587921133751281394931985831541408977352013739452579 : Int) = (192619630978887810965361060905440071391352660265387799696892987276552023016364737939331250693461197720365070832868568316190555546146328212504922822493 : Int) * 1894627562259 * 2139371526811060455736480644325330421026796876670242640205982775159256766460304307153730126023570220865597045179970573577916215480087865275162834481 := rfl
  have hBridge32 : ((-q11EdgeS000G036082E0LogY) * q11EdgeS000G036082E0LogP6) = N3.frac (192619630978887810965361060905440071391352660265387799696892987276552023016364737939331250693461197720365070832868568316190555546146328212504922822493) (4053312260608354331330681895654038397314694282160896882419497166927326347936937221753989683426805704734492346587921133751281394931985831541408977352013739452579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1894627562259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1894627562259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3589613599671480921183081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-304395693293 : Int) * (-304395693293 : Int) * (3589613599671480921183081 : Int) = (92656738095326125183849 : Int) * 1894627562259 * 1894627562259 := rfl
  have hBridge37 : (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogY) = N3.frac (92656738095326125183849) (3589613599671480921183081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G036082E0LogY ^ 2) = (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogY) := pow_two q11EdgeS000G036082E0LogY
  have hBridge39 : (q11EdgeS000G036082E0LogY ^ 2) = N3.frac (92656738095326125183849) (3589613599671480921183081) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3589613599671480921183081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3589613599671480921183081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3589613599671480921183081 - (92656738095326125183849 : Int) * 1) * (3589613599671480921183081 : Int) = (3496956861576154795999232 : Int) * 1 * 3589613599671480921183081 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G036082E0LogY ^ 2)) = N3.frac (3496956861576154795999232) (3589613599671480921183081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4053312260608354331330681895654038397314694282160896882419497166927326347936937221753989683426805704734492346587921133751281394931985831541408977352013739452579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3589613599671480921183081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3948686321876638422725434559980926489776157775064499659542793421399881692655954156161183186927695129691791232619552726034489739117604960061210631063797957132288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3496956861576154795999232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (192619630978887810965361060905440071391352660265387799696892987276552023016364737939331250693461197720365070832868568316190555546146328212504922822493 : Int) * 3589613599671480921183081 * (3948686321876638422725434559980926489776157775064499659542793421399881692655954156161183186927695129691791232619552726034489739117604960061210631063797957132288 : Int) = (192619630978887810965361060905440071391352660265387799696892987276552023016364737939331250693461197720365070832868568316190555546146328212504922822493 : Int) * 4053312260608354331330681895654038397314694282160896882419497166927326347936937221753989683426805704734492346587921133751281394931985831541408977352013739452579 * (3496956861576154795999232 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G036082E0LogY) * q11EdgeS000G036082E0LogP6) / ((1 : Rat) - (q11EdgeS000G036082E0LogY ^ 2))) = N3.frac (192619630978887810965361060905440071391352660265387799696892987276552023016364737939331250693461197720365070832868568316190555546146328212504922822493) (3948686321876638422725434559980926489776157775064499659542793421399881692655954156161183186927695129691791232619552726034489739117604960061210631063797957132288) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3948686321876638422725434559980926489776157775064499659542793421399881692655954156161183186927695129691791232619552726034489739117604960061210631063797957132288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1974343160938319211362717279990463244888078887532249829771396710699940846327977078080591593463847564845895616309776363017244869558802480030605315531898978566144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (192619630978887810965361060905440071391352660265387799696892987276552023016364737939331250693461197720365070832868568316190555546146328212504922822493 : Int) * (1974343160938319211362717279990463244888078887532249829771396710699940846327977078080591593463847564845895616309776363017244869558802480030605315531898978566144 : Int) = (192619630978887810965361060905440071391352660265387799696892987276552023016364737939331250693461197720365070832868568316190555546146328212504922822493 : Int) * 1 * 3948686321876638422725434559980926489776157775064499659542793421399881692655954156161183186927695129691791232619552726034489739117604960061210631063797957132288 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G036082E0LogY) * q11EdgeS000G036082E0LogP6) / ((1 : Rat) - (q11EdgeS000G036082E0LogY ^ 2)))) = N3.frac (192619630978887810965361060905440071391352660265387799696892987276552023016364737939331250693461197720365070832868568316190555546146328212504922822493) (1974343160938319211362717279990463244888078887532249829771396710699940846327977078080591593463847564845895616309776363017244869558802480030605315531898978566144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G036082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G036082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G036082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G036082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((198778983621 : Int) * 1099511627776 - (795115934483 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G036082E0LogUp - q11EdgeS000G036082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795115934483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (795115934483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (795115934483 : Int) = (1 : Int) * 1099511627776 * (795115934483 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G036082E0LogUp - q11EdgeS000G036082E0LogDown) / q11EdgeS000G036082E0LogDown) = N3.frac (1) (795115934483) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (144911160770157792721926077261812727368259463114630831006429257738610251433383822814960693612009232116076733720273875604554471203084046905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1974343160938319211362717279990463244888078887532249829771396710699940846327977078080591593463847564845895616309776363017244869558802480030605315531898978566144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (760122116961252896374646152796328349281910371699916184461987733619477225836271175061027763483581312465669812279263899761639274780138954811783046479781106747965440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-46970554756849940742458325964160001580023143145439351787643799295422865340040119958249320696562787312969461046011808390427464189194321064 : Int) * 1974343160938319211362717279990463244888078887532249829771396710699940846327977078080591593463847564845895616309776363017244869558802480030605315531898978566144 - (192619630978887810965361060905440071391352660265387799696892987276552023016364737939331250693461197720365070832868568316190555546146328212504922822493 : Int) * 144911160770157792721926077261812727368259463114630831006429257738610251433383822814960693612009232116076733720273875604554471203084046905) * (760122116961252896374646152796328349281910371699916184461987733619477225836271175061027763483581312465669812279263899761639274780138954811783046479781106747965440 : Int) = (-246381005697665904057901873439624501758981435468550822591503626767127408994490713529996019222963611440449190475625918971346209526627418916571833264549577844794077 : Int) * 144911160770157792721926077261812727368259463114630831006429257738610251433383822814960693612009232116076733720273875604554471203084046905 * 1974343160938319211362717279990463244888078887532249829771396710699940846327977078080591593463847564845895616309776363017244869558802480030605315531898978566144 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082E0LogY) * q11EdgeS000G036082E0LogP6) / ((1 : Rat) - (q11EdgeS000G036082E0LogY ^ 2))))) = N3.frac (-246381005697665904057901873439624501758981435468550822591503626767127408994490713529996019222963611440449190475625918971346209526627418916571833264549577844794077) (760122116961252896374646152796328349281910371699916184461987733619477225836271175061027763483581312465669812279263899761639274780138954811783046479781106747965440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G036082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (760122116961252896374646152796328349281910371699916184461987733619477225836271175061027763483581312465669812279263899761639274780138954811783046479781106747965440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (72490894027829446446861853866226992538634335679999941297720692979762766440989606386282707546575671431128483989645376182712485769285102349451355598428831744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-246381005697665904057901873439624501758981435468550822591503626767127408994490713529996019222963611440449190475625918971346209526627418916571833264549577844794077 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 760122116961252896374646152796328349281910371699916184461987733619477225836271175061027763483581312465669812279263899761639274780138954811783046479781106747965440) * (72490894027829446446861853866226992538634335679999941297720692979762766440989606386282707546575671431128483989645376182712485769285102349451355598428831744000000000000000000000 : Int) = (127243852716558683494431895262500177379773938556829430048386512950541438581720643260244760166290909987822412159488948964692000202346364925665463461711363078106626775516342621619 : Int) * 760122116961252896374646152796328349281910371699916184461987733619477225836271175061027763483581312465669812279263899761639274780138954811783046479781106747965440 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082E0LogY) * q11EdgeS000G036082E0LogP6) / ((1 : Rat) - (q11EdgeS000G036082E0LogY ^ 2))))) + ((q11EdgeS000G036082E0LogK : Rat) * L2.lo)) = N3.frac (127243852716558683494431895262500177379773938556829430048386512950541438581720643260244760166290909987822412159488948964692000202346364925665463461711363078106626775516342621619) (72490894027829446446861853866226992538634335679999941297720692979762766440989606386282707546575671431128483989645376182712485769285102349451355598428831744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (144911160770157792721926077261812727368259463114630831006429257738610251433383822814960693612009232116076733720273875604554471203084046905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1974343160938319211362717279990463244888078887532249829771396710699940846327977078080591593463847564845895616309776363017244869558802480030605315531898978566144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (760122116961252896374646152796328349281910371699916184461987733619477225836271175061027763483581312465669812279263899761639274780138954811783046479781106747965440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-46970554756849940742458325964160001580023143145439351787643799295422865340040119958249320696562787312969461046011808390427464189194321064 : Int) * 1974343160938319211362717279990463244888078887532249829771396710699940846327977078080591593463847564845895616309776363017244869558802480030605315531898978566144 + (192619630978887810965361060905440071391352660265387799696892987276552023016364737939331250693461197720365070832868568316190555546146328212504922822493 : Int) * 144911160770157792721926077261812727368259463114630831006429257738610251433383822814960693612009232116076733720273875604554471203084046905) * (760122116961252896374646152796328349281910371699916184461987733619477225836271175061027763483581312465669812279263899761639274780138954811783046479781106747965440 : Int) = (-246381005549348788204158258996296484861792580497209274187155021000519808791545655807395171009678548406484068230944814430037411923160691146039160540920787271474467 : Int) * 144911160770157792721926077261812727368259463114630831006429257738610251433383822814960693612009232116076733720273875604554471203084046905 * 1974343160938319211362717279990463244888078887532249829771396710699940846327977078080591593463847564845895616309776363017244869558802480030605315531898978566144 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082E0LogY) * q11EdgeS000G036082E0LogP6) / ((1 : Rat) - (q11EdgeS000G036082E0LogY ^ 2))))) = N3.frac (-246381005549348788204158258996296484861792580497209274187155021000519808791545655807395171009678548406484068230944814430037411923160691146039160540920787271474467) (760122116961252896374646152796328349281910371699916184461987733619477225836271175061027763483581312465669812279263899761639274780138954811783046479781106747965440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (760122116961252896374646152796328349281910371699916184461987733619477225836271175061027763483581312465669812279263899761639274780138954811783046479781106747965440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795115934483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (760122116961252896374646152796328349281910371699916184461987733619477225836271175061027763483581312465669812279263899761639274780138954811783046479781106747965440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-246381005549348788204158258996296484861792580497209274187155021000519808791545655807395171009678548406484068230944814430037411923160691146039160540920787271474467 : Int) * 795115934483 + (1 : Int) * 760122116961252896374646152796328349281910371699916184461987733619477225836271175061027763483581312465669812279263899761639274780138954811783046479781106747965440) * (760122116961252896374646152796328349281910371699916184461987733619477225836271175061027763483581312465669812279263899761639274780138954811783046479781106747965440 : Int) = (-246381005548392799166590424025416147980176112180450379785844519545232641158560230993729808104172170414411278576229490351207214099849740209768589396017662762474787 : Int) * 760122116961252896374646152796328349281910371699916184461987733619477225836271175061027763483581312465669812279263899761639274780138954811783046479781106747965440 * 795115934483 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082E0LogY) * q11EdgeS000G036082E0LogP6) / ((1 : Rat) - (q11EdgeS000G036082E0LogY ^ 2))))) + ((q11EdgeS000G036082E0LogUp - q11EdgeS000G036082E0LogDown) / q11EdgeS000G036082E0LogDown)) = N3.frac (-246381005548392799166590424025416147980176112180450379785844519545232641158560230993729808104172170414411278576229490351207214099849740209768589396017662762474787) (760122116961252896374646152796328349281910371699916184461987733619477225836271175061027763483581312465669812279263899761639274780138954811783046479781106747965440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G036082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (760122116961252896374646152796328349281910371699916184461987733619477225836271175061027763483581312465669812279263899761639274780138954811783046479781106747965440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (72490894027829446446861853866226992538634335679999941297720692979762766440989606386282707546575671431128483989645376182712485769285102349451355598428831744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-246381005548392799166590424025416147980176112180450379785844519545232641158560230993729808104172170414411278576229490351207214099849740209768589396017662762474787 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 760122116961252896374646152796328349281910371699916184461987733619477225836271175061027763483581312465669812279263899761639274780138954811783046479781106747965440) * (72490894027829446446861853866226992538634335679999941297720692979762766440989606386282707546575671431128483989645376182712485769285102349451355598428831744000000000000000000000 : Int) = (127243852730794476121155357917099568598715556689085883357779903447462454930494260598151086726912195860398266955883981137613753595864380825904278930773436971344183150966414273101 : Int) * 760122116961252896374646152796328349281910371699916184461987733619477225836271175061027763483581312465669812279263899761639274780138954811783046479781106747965440 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082E0LogY) * q11EdgeS000G036082E0LogP6) / ((1 : Rat) - (q11EdgeS000G036082E0LogY ^ 2))))) + ((q11EdgeS000G036082E0LogUp - q11EdgeS000G036082E0LogDown) / q11EdgeS000G036082E0LogDown)) + ((q11EdgeS000G036082E0LogK : Rat) * L2.hi)) = N3.frac (127243852730794476121155357917099568598715556689085883357779903447462454930494260598151086726912195860398266955883981137613753595864380825904278930773436971344183150966414273101) (72490894027829446446861853866226992538634335679999941297720692979762766440989606386282707546575671431128483989645376182712485769285102349451355598428831744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (72490894027829446446861853866226992538634335679999941297720692979762766440989606386282707546575671431128483989645376182712485769285102349451355598428831744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1929981654953 : Int) * 72490894027829446446861853866226992538634335679999941297720692979762766440989606386282707546575671431128483989645376182712485769285102349451355598428831744000000000000000000000 ≤ (127243852716558683494431895262500177379773938556829430048386512950541438581720643260244760166290909987822412159488948964692000202346364925665463461711363078106626775516342621619 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20218546050070694337900308650499755326111585365947772817768802417662921503562130147426208366403240380722359756198099385849905892831161386734292809261806008480018786433938489344 rfl
  have hInt115 : (127243852716558683494431895262500177379773938556829430048386512950541438581720643260244760166290909987822412159488948964692000202346364925665463461711363078106626775516342621619 : Int) * 1099511627776 < ((1929981654953 : Int)+1) * 72490894027829446446861853866226992538634335679999941297720692979762766440989606386282707546575671431128483989645376182712485769285102349451355598428831744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52272347977758752108961545215727237212522750314052168479951890562099844937427476238856499180172431050406124233447276796862579876453940962717062789167025735519981213566061510655 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082E0LogY) * q11EdgeS000G036082E0LogP6) / ((1 : Rat) - (q11EdgeS000G036082E0LogY ^ 2))))) + ((q11EdgeS000G036082E0LogK : Rat) * L2.lo))) = N3.frac (1929981654953) 1099511627776 := root129_rdn_cert (1929981654953 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (72490894027829446446861853866226992538634335679999941297720692979762766440989606386282707546575671431128483989645376182712485769285102349451355598428831744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1929981655170 : Int)-1) * 72490894027829446446861853866226992538634335679999941297720692979762766440989606386282707546575671431128483989645376182712485769285102349451355598428831744000000000000000000000 < (127243852730794476121155357917099568598715556689085883357779903447462454930494260598151086726912195860398266955883981137613753595864380825904278930773436971344183150966414273101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14604959729203442585462565862608723489784908577629388915335320533293510774928095187694949936168836475888699161884227506998529380679077431771317888653398332154904923240321253375 rfl
  have hInt119 : (127243852730794476121155357917099568598715556689085883357779903447462454930494260598151086726912195860398266955883981137613753595864380825904278930773436971344183150966414273101 : Int) * 1099511627776 ≤ (1929981655170 : Int) * 72490894027829446446861853866226992538634335679999941297720692979762766440989606386282707546575671431128483989645376182712485769285102349451355598428831744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57885934298626003861399288003618269048849427102370552382385372446469255666061511198587757610406834955239784827761148675713956388606024917680037709775433411845095076759678746624 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082E0LogY) * q11EdgeS000G036082E0LogP6) / ((1 : Rat) - (q11EdgeS000G036082E0LogY ^ 2))))) + ((q11EdgeS000G036082E0LogUp - q11EdgeS000G036082E0LogDown) / q11EdgeS000G036082E0LogDown)) + ((q11EdgeS000G036082E0LogK : Rat) * L2.hi))) = N3.frac (1929981655170) 1099511627776 := root129_rup_cert (1929981655170 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G036082E0LogPositive.lo = N3.frac (1929981654953) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G036082E0LogPositive.hi = N3.frac (964990827585) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1929981654953 : Int) * 1099511627776 = (1929981654953 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082E0LogY) * q11EdgeS000G036082E0LogP6) / ((1 : Rat) - (q11EdgeS000G036082E0LogY ^ 2))))) + ((q11EdgeS000G036082E0LogK : Rat) * L2.lo))) = q11EdgeS000G036082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1929981655170 : Int) * 549755813888 = (964990827585 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G036082E0LogY * q11EdgeS000G036082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082E0LogY) * q11EdgeS000G036082E0LogP6) / ((1 : Rat) - (q11EdgeS000G036082E0LogY ^ 2))))) + ((q11EdgeS000G036082E0LogUp - q11EdgeS000G036082E0LogDown) / q11EdgeS000G036082E0LogDown)) + ((q11EdgeS000G036082E0LogK : Rat) * L2.hi))) = q11EdgeS000G036082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G036082E0LogValue : QI := ⟨((1929981654953 : Rat) / 1099511627776), ((964990827585 : Rat) / 549755813888)⟩
theorem q11EdgeS000G036082E0LogValue_exact : logI q11EdgeS000G036082E0LogArgument = q11EdgeS000G036082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G036082E0LogArgument q11EdgeS000G036082E0LogK q11EdgeS000G036082E0LogPositive q11EdgeS000G036082E0LogValue q11EdgeS000G036082E0LogK_exact q11EdgeS000G036082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082E0LogArgument = N3.frac (231772249299233399592081187697281439780401) (40062755638585110169598444740410025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40062755638585110169598444740410025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40062755638585110169598444740410024999999 rfl
  have hInt7 : (0 : Int) * 40062755638585110169598444740410025000000 < (231772249299233399592081187697281439780401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231772249299233399592081187697281439780400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G036082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G036082E0LogPositive.lo = N3.frac (1929981654953) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G036082E0LogPositive.hi = N3.frac (964990827585) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G036082E0LogValue.lo = N3.frac (1929981654953) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G036082E0LogValue.hi = N3.frac (964990827585) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1929981654953 : Int) * 1099511627776 = (1929981654953 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G036082E0LogPositive.lo = q11EdgeS000G036082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (964990827585 : Int) * 549755813888 = (964990827585 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G036082E0LogPositive.hi = q11EdgeS000G036082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G036082E0AtanMagnitude : Rat := ((481256444493095870201 : Rat) / 12825128970000000000)
def q11EdgeS000G036082E0AtanReduced : Rat := ((12825128970000000000 : Rat) / 481256444493095870201)
def q11EdgeS000G036082E0AtanRatio : Rat := ((12825128970000000000 : Rat) / 481256444493095870201)
def q11EdgeS000G036082E0AtanDown : Rat := ((3662646649 : Rat) / 137438953472)
def q11EdgeS000G036082E0AtanUp : Rat := ((29301173193 : Rat) / 1099511627776)
def q11EdgeS000G036082E0AtanIndex : Nat := 0
theorem q11EdgeS000G036082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G036082E0AtanArgument = q11EdgeS000G036082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G036082E0AtanArgument = N3.frac (481256444493095870201) (12825128970000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12825128970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12825128969999999999 rfl
  have hInt5 : (0 : Int) * 12825128970000000000 ≤ (481256444493095870201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 481256444493095870201 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G036082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G036082E0AtanMagnitude = N3.frac (481256444493095870201) (12825128970000000000) := rfl
  have hInt8 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (481256444493095870201 : Int) * 12825128970000000000 = (481256444493095870201 : Int) * 12825128970000000000 := rfl
  have hBridge11 : q11EdgeS000G036082E0AtanArgument = q11EdgeS000G036082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G036082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G036082E0AtanMagnitude = q11EdgeS000G036082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G036082E0AtanMagnitude = N3.frac (481256444493095870201) (12825128970000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12825128970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12825128969999999999 rfl
  have hInt5 : (1 : Int) * 12825128970000000000 < (481256444493095870201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 468431315523095870200 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G036082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (481256444493095870201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (481256444493095870201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12825128970000000000 * (481256444493095870201 : Int) = (12825128970000000000 : Int) * 1 * (481256444493095870201 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G036082E0AtanMagnitude) = N3.frac (12825128970000000000) (481256444493095870201) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G036082E0AtanReduced = N3.frac (12825128970000000000) (481256444493095870201) := rfl
  have hInt14 : (481256444493095870201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (481256444493095870201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12825128970000000000 : Int) * 481256444493095870201 = (12825128970000000000 : Int) * 481256444493095870201 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G036082E0AtanMagnitude) = q11EdgeS000G036082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G036082E0AtanIndex_exact : atIdx q11EdgeS000G036082E0AtanReduced = q11EdgeS000G036082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G036082E0AtanReduced = N3.frac (12825128970000000000) (481256444493095870201) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (481256444493095870201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481256444493095870200 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12825128970000000000 : Int) * 8 < (1 : Int) * 481256444493095870201 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 378655412733095870200 rfl
  have hBridge13 : q11EdgeS000G036082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G036082E0AtanIndex]
theorem q11EdgeS000G036082E0AtanRatio_exact : (q11EdgeS000G036082E0AtanReduced - (q11EdgeS000G036082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G036082E0AtanReduced * ((q11EdgeS000G036082E0AtanIndex : Rat) / 4)) = q11EdgeS000G036082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G036082E0AtanReduced = N3.frac (12825128970000000000) (481256444493095870201) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G036082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G036082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G036082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G036082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (481256444493095870201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (481256444493095870201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12825128970000000000 : Int) * 1 - (0 : Int) * 481256444493095870201) * (481256444493095870201 : Int) = (12825128970000000000 : Int) * 481256444493095870201 * 1 := rfl
  have hBridge16 : (q11EdgeS000G036082E0AtanReduced - ((q11EdgeS000G036082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (12825128970000000000) (481256444493095870201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (481256444493095870201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12825128970000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 481256444493095870201 * 1 := rfl
  have hBridge22 : (q11EdgeS000G036082E0AtanReduced * ((q11EdgeS000G036082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G036082E0AtanReduced * ((q11EdgeS000G036082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (481256444493095870201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (481256444493095870201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12825128970000000000 : Int) * 1 * (481256444493095870201 : Int) = (12825128970000000000 : Int) * 481256444493095870201 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G036082E0AtanReduced - ((q11EdgeS000G036082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G036082E0AtanReduced * ((q11EdgeS000G036082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12825128970000000000) (481256444493095870201) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G036082E0AtanRatio = N3.frac (12825128970000000000) (481256444493095870201) := rfl
  have hInt35 : (481256444493095870201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (481256444493095870201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12825128970000000000 : Int) * 481256444493095870201 = (12825128970000000000 : Int) * 481256444493095870201 := rfl
  have hBridge38 : ((q11EdgeS000G036082E0AtanReduced - ((q11EdgeS000G036082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G036082E0AtanReduced * ((q11EdgeS000G036082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G036082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G036082E0AtanDown_exact : rdn q11EdgeS000G036082E0AtanRatio = q11EdgeS000G036082E0AtanDown := by
  have hBridge1 : q11EdgeS000G036082E0AtanRatio = N3.frac (12825128970000000000) (481256444493095870201) := rfl
  have hInt2 : 0 < (481256444493095870201 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (29301173192 : Int) * 481256444493095870201 ≤ (12825128970000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 383497529700547148408 rfl
  have hInt4 : (12825128970000000000 : Int) * 1099511627776 < ((29301173192 : Int)+1) * 481256444493095870201 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97758914792548721792 rfl
  have hBridge5 : (rdn q11EdgeS000G036082E0AtanRatio) = N3.frac (29301173192) 1099511627776 := root129_rdn_cert (29301173192 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G036082E0AtanDown = N3.frac (3662646649) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29301173192 : Int) * 137438953472 = (3662646649 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G036082E0AtanRatio) = q11EdgeS000G036082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G036082E0AtanUp_exact : rup q11EdgeS000G036082E0AtanRatio = q11EdgeS000G036082E0AtanUp := by
  have hBridge1 : q11EdgeS000G036082E0AtanRatio = N3.frac (12825128970000000000) (481256444493095870201) := rfl
  have hInt2 : 0 < (481256444493095870201 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((29301173193 : Int)-1) * 481256444493095870201 < (12825128970000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383497529700547148407 rfl
  have hInt4 : (12825128970000000000 : Int) * 1099511627776 ≤ (29301173193 : Int) * 481256444493095870201 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97758914792548721793 rfl
  have hBridge5 : (rup q11EdgeS000G036082E0AtanRatio) = N3.frac (29301173193) 1099511627776 := root129_rup_cert (29301173193 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G036082E0AtanUp = N3.frac (29301173193) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29301173193 : Int) * 1099511627776 = (29301173193 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G036082E0AtanRatio) = q11EdgeS000G036082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G036082E0AtanH0 : Rat := ((8331033037415875209974627271282098103438983530787033372287748831696539249463083450741335049405631825502924478858357 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS000G036082E0AtanH1 : Rat := ((146985907474125889403958899482610036339048901310957208298944111051050227685609782745193358203 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS000G036082E0AtanH2 : Rat := ((4668442688718350912602424698582669994378091779476911111183930606211477 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS000G036082E0AtanH3 : Rat := ((35304879792176697975170873156782978001373014239 : Rat) / (693 * 2 ^ 148))
def q11EdgeS000G036082E0AtanH4 : Rat := ((207663390421985511039815 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G036082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G036082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G036082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G036082E0AtanP1 : Rat := ((13414980475430929201 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G036082E0AtanP2 : Rat := ((179961701156193039260230400926274498401 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G036082E0AtanP3 : Rat := ((2414182707335665299096738315037567028286902849977618707601 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G036082E0AtanP4 : Rat := ((32386213883030931083657954718556544039777799475155228593367627188024151556801 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G036082E0AtanP5 : Rat := ((434460426913990039580371680718036945061258554694055398519555295233135412446327392859550161046001 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G036082E0AtanP6 : Rat := ((5828278144398562569951327913553727541980281957171201814736902283569140677248688112678821146504588047949449535175201 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G036082E0AtanH6_exact : hsum (-q11EdgeS000G036082E0AtanDown ^ 2) 6 0 = q11EdgeS000G036082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G036082E0AtanDown = N3.frac (3662646649) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3662646649 : Int) * (3662646649 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13414980475430929201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanDown) = N3.frac (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082E0AtanDown ^ 2) = (q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanDown) := pow_two q11EdgeS000G036082E0AtanDown
  have hBridge8 : (q11EdgeS000G036082E0AtanDown ^ 2) = N3.frac (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082E0AtanDown ^ 2)) = N3.frac (-13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G036082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G036082E0AtanH5_exact : hsum (-q11EdgeS000G036082E0AtanDown ^ 2) 5 1 = q11EdgeS000G036082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G036082E0AtanDown = N3.frac (3662646649) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3662646649 : Int) * (3662646649 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13414980475430929201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanDown) = N3.frac (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082E0AtanDown ^ 2) = (q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanDown) := pow_two q11EdgeS000G036082E0AtanDown
  have hBridge8 : (q11EdgeS000G036082E0AtanDown ^ 2) = N3.frac (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082E0AtanDown ^ 2)) = N3.frac (-13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13414980475430929201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G036082E0AtanDown ^ 2)) * q11EdgeS000G036082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G036082E0AtanDown ^ 2)) * q11EdgeS000G036082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G036082E0AtanDown ^ 2)) * q11EdgeS000G036082E0AtanH6)) = q11EdgeS000G036082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082E0AtanDown ^ 2) 5 0 q11EdgeS000G036082E0AtanH6 q11EdgeS000G036082E0AtanH5 q11EdgeS000G036082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ed885793660294e6 : q11EdgeS000G036082E0AtanH4 = N3.frac (207663390421985511039815) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G036082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082E0AtanH4_exact : hsum (-q11EdgeS000G036082E0AtanDown ^ 2) 4 2 = q11EdgeS000G036082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G036082E0AtanDown = N3.frac (3662646649) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3662646649 : Int) * (3662646649 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13414980475430929201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanDown) = N3.frac (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082E0AtanDown ^ 2) = (q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanDown) := pow_two q11EdgeS000G036082E0AtanDown
  have hBridge8 : (q11EdgeS000G036082E0AtanDown ^ 2) = N3.frac (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082E0AtanDown ^ 2)) = N3.frac (-13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082E0AtanH4 = N3.frac (207663390421985511039815) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ed885793660294e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13414980475430929201 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-13414980475430929201 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G036082E0AtanDown ^ 2)) * q11EdgeS000G036082E0AtanH5) = N3.frac (-13414980475430929201) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-13414980475430929201 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207663390421985511039815 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G036082E0AtanDown ^ 2)) * q11EdgeS000G036082E0AtanH5)) = N3.frac (207663390421985511039815) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207663390421985511039815 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207663390421985511039815 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G036082E0AtanDown ^ 2)) * q11EdgeS000G036082E0AtanH5)) = q11EdgeS000G036082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082E0AtanDown ^ 2) 4 1 q11EdgeS000G036082E0AtanH5 q11EdgeS000G036082E0AtanH4 q11EdgeS000G036082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ba61c6908934d2a7 : q11EdgeS000G036082E0AtanH3 = N3.frac (35304879792176697975170873156782978001373014239) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G036082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082E0AtanH3_exact : hsum (-q11EdgeS000G036082E0AtanDown ^ 2) 3 3 = q11EdgeS000G036082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G036082E0AtanDown = N3.frac (3662646649) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3662646649 : Int) * (3662646649 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13414980475430929201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanDown) = N3.frac (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082E0AtanDown ^ 2) = (q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanDown) := pow_two q11EdgeS000G036082E0AtanDown
  have hBridge8 : (q11EdgeS000G036082E0AtanDown ^ 2) = N3.frac (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082E0AtanDown ^ 2)) = N3.frac (-13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082E0AtanH3 = N3.frac (35304879792176697975170873156782978001373014239) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ba61c6908934d2a7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082E0AtanH4 = N3.frac (207663390421985511039815) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ed885793660294e6
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13414980475430929201 : Int) * (207663390421985511039815 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-2785800327972725860243512441718089157137815 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082E0AtanDown ^ 2)) * q11EdgeS000G036082E0AtanH4) = N3.frac (-2785800327972725860243512441718089157137815) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-2785800327972725860243512441718089157137815 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35304879792176697975170873156782978001373014239 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G036082E0AtanDown ^ 2)) * q11EdgeS000G036082E0AtanH4)) = N3.frac (35304879792176697975170873156782978001373014239) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35304879792176697975170873156782978001373014239 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35304879792176697975170873156782978001373014239 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G036082E0AtanDown ^ 2)) * q11EdgeS000G036082E0AtanH4)) = q11EdgeS000G036082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082E0AtanDown ^ 2) 3 2 q11EdgeS000G036082E0AtanH4 q11EdgeS000G036082E0AtanH3 q11EdgeS000G036082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_64a300ea9a90cca3 : q11EdgeS000G036082E0AtanH2 = N3.frac (4668442688718350912602424698582669994378091779476911111183930606211477) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G036082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082E0AtanH2_exact : hsum (-q11EdgeS000G036082E0AtanDown ^ 2) 2 4 = q11EdgeS000G036082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G036082E0AtanDown = N3.frac (3662646649) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3662646649 : Int) * (3662646649 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13414980475430929201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanDown) = N3.frac (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082E0AtanDown ^ 2) = (q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanDown) := pow_two q11EdgeS000G036082E0AtanDown
  have hBridge8 : (q11EdgeS000G036082E0AtanDown ^ 2) = N3.frac (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082E0AtanDown ^ 2)) = N3.frac (-13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082E0AtanH2 = N3.frac (4668442688718350912602424698582669994378091779476911111183930606211477) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_64a300ea9a90cca3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082E0AtanH3 = N3.frac (35304879792176697975170873156782978001373014239) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ba61c6908934d2a7
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13414980475430929201 : Int) * (35304879792176697975170873156782978001373014239 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-473614273099486364727133048696203965908698345648614233453973893039 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082E0AtanDown ^ 2)) * q11EdgeS000G036082E0AtanH3) = N3.frac (-473614273099486364727133048696203965908698345648614233453973893039) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-473614273099486364727133048696203965908698345648614233453973893039 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4668442688718350912602424698582669994378091779476911111183930606211477 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G036082E0AtanDown ^ 2)) * q11EdgeS000G036082E0AtanH3)) = N3.frac (4668442688718350912602424698582669994378091779476911111183930606211477) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4668442688718350912602424698582669994378091779476911111183930606211477 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4668442688718350912602424698582669994378091779476911111183930606211477 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G036082E0AtanDown ^ 2)) * q11EdgeS000G036082E0AtanH3)) = q11EdgeS000G036082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082E0AtanDown ^ 2) 2 3 q11EdgeS000G036082E0AtanH3 q11EdgeS000G036082E0AtanH2 q11EdgeS000G036082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b4b7e1232fceb972 : q11EdgeS000G036082E0AtanH1 = N3.frac (146985907474125889403958899482610036339048901310957208298944111051050227685609782745193358203) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G036082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082E0AtanH1_exact : hsum (-q11EdgeS000G036082E0AtanDown ^ 2) 1 5 = q11EdgeS000G036082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G036082E0AtanDown = N3.frac (3662646649) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3662646649 : Int) * (3662646649 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13414980475430929201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanDown) = N3.frac (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082E0AtanDown ^ 2) = (q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanDown) := pow_two q11EdgeS000G036082E0AtanDown
  have hBridge8 : (q11EdgeS000G036082E0AtanDown ^ 2) = N3.frac (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082E0AtanDown ^ 2)) = N3.frac (-13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082E0AtanH1 = N3.frac (146985907474125889403958899482610036339048901310957208298944111051050227685609782745193358203) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b4b7e1232fceb972
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082E0AtanH2 = N3.frac (4668442688718350912602424698582669994378091779476911111183930606211477) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_64a300ea9a90cca3
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13414980475430929201 : Int) * (4668442688718350912602424698582669994378091779476911111183930606211477 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-62627067519824948544523649441949661853973356802564793852277636719172391056085732420639877 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082E0AtanDown ^ 2)) * q11EdgeS000G036082E0AtanH2) = N3.frac (-62627067519824948544523649441949661853973356802564793852277636719172391056085732420639877) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-62627067519824948544523649441949661853973356802564793852277636719172391056085732420639877 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146985907474125889403958899482610036339048901310957208298944111051050227685609782745193358203 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G036082E0AtanDown ^ 2)) * q11EdgeS000G036082E0AtanH2)) = N3.frac (146985907474125889403958899482610036339048901310957208298944111051050227685609782745193358203) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146985907474125889403958899482610036339048901310957208298944111051050227685609782745193358203 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146985907474125889403958899482610036339048901310957208298944111051050227685609782745193358203 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G036082E0AtanDown ^ 2)) * q11EdgeS000G036082E0AtanH2)) = q11EdgeS000G036082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082E0AtanDown ^ 2) 1 4 q11EdgeS000G036082E0AtanH2 q11EdgeS000G036082E0AtanH1 q11EdgeS000G036082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_79b7cfd144c6847f : q11EdgeS000G036082E0AtanH0 = N3.frac (8331033037415875209974627271282098103438983530787033372287748831696539249463083450741335049405631825502924478858357) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G036082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082E0AtanH0_exact : hsum (-q11EdgeS000G036082E0AtanDown ^ 2) 0 6 = q11EdgeS000G036082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G036082E0AtanDown = N3.frac (3662646649) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3662646649 : Int) * (3662646649 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13414980475430929201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanDown) = N3.frac (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082E0AtanDown ^ 2) = (q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanDown) := pow_two q11EdgeS000G036082E0AtanDown
  have hBridge8 : (q11EdgeS000G036082E0AtanDown ^ 2) = N3.frac (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082E0AtanDown ^ 2)) = N3.frac (-13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082E0AtanH0 = N3.frac (8331033037415875209974627271282098103438983530787033372287748831696539249463083450741335049405631825502924478858357) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_79b7cfd144c6847f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082E0AtanH1 = N3.frac (146985907474125889403958899482610036339048901310957208298944111051050227685609782745193358203) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b4b7e1232fceb972
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13414980475430929201 : Int) * (146985907474125889403958899482610036339048901310957208298944111051050227685609782745193358203 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-1971813078928895893712203021955963614318261947510860161032701855183525087565644018823188703269095846865925585803 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082E0AtanDown ^ 2)) * q11EdgeS000G036082E0AtanH1) = N3.frac (-1971813078928895893712203021955963614318261947510860161032701855183525087565644018823188703269095846865925585803) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-1971813078928895893712203021955963614318261947510860161032701855183525087565644018823188703269095846865925585803 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8331033037415875209974627271282098103438983530787033372287748831696539249463083450741335049405631825502924478858357 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G036082E0AtanDown ^ 2)) * q11EdgeS000G036082E0AtanH1)) = N3.frac (8331033037415875209974627271282098103438983530787033372287748831696539249463083450741335049405631825502924478858357) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8331033037415875209974627271282098103438983530787033372287748831696539249463083450741335049405631825502924478858357 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8331033037415875209974627271282098103438983530787033372287748831696539249463083450741335049405631825502924478858357 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G036082E0AtanDown ^ 2)) * q11EdgeS000G036082E0AtanH1)) = q11EdgeS000G036082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082E0AtanDown ^ 2) 0 5 q11EdgeS000G036082E0AtanH1 q11EdgeS000G036082E0AtanH0 q11EdgeS000G036082E0AtanH1_exact hBridge33
theorem q11EdgeS000G036082E0AtanP0_exact : (q11EdgeS000G036082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G036082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G036082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G036082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_eeb40f812f0efbe4 : q11EdgeS000G036082E0AtanP1 = N3.frac (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G036082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082E0AtanP1_exact : (q11EdgeS000G036082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G036082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G036082E0AtanP1 = N3.frac (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_eeb40f812f0efbe4
  have hBridge2 : q11EdgeS000G036082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G036082E0AtanDown = N3.frac (3662646649) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3662646649 : Int) * (3662646649 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13414980475430929201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanDown) = N3.frac (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082E0AtanDown ^ 2) = (q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanDown) := pow_two q11EdgeS000G036082E0AtanDown
  have hBridge10 : (q11EdgeS000G036082E0AtanDown ^ 2) = N3.frac (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13414980475430929201 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13414980475430929201 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082E0AtanP0 * (q11EdgeS000G036082E0AtanDown ^ 2)) = N3.frac (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13414980475430929201 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (13414980475430929201 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082E0AtanP0 * (q11EdgeS000G036082E0AtanDown ^ 2)) = q11EdgeS000G036082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082E0AtanDown ^ 2) 0 q11EdgeS000G036082E0AtanP0 q11EdgeS000G036082E0AtanP1 q11EdgeS000G036082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4b4dfa4c33ff3759 : q11EdgeS000G036082E0AtanP2 = N3.frac (179961701156193039260230400926274498401) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G036082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082E0AtanP2_exact : (q11EdgeS000G036082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G036082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G036082E0AtanP2 = N3.frac (179961701156193039260230400926274498401) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4b4dfa4c33ff3759
  have hBridge2 : q11EdgeS000G036082E0AtanP1 = N3.frac (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_eeb40f812f0efbe4
  have hBridge3 : q11EdgeS000G036082E0AtanDown = N3.frac (3662646649) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3662646649 : Int) * (3662646649 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13414980475430929201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanDown) = N3.frac (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082E0AtanDown ^ 2) = (q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanDown) := pow_two q11EdgeS000G036082E0AtanDown
  have hBridge10 : (q11EdgeS000G036082E0AtanDown ^ 2) = N3.frac (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13414980475430929201 : Int) * (13414980475430929201 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (179961701156193039260230400926274498401 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082E0AtanP1 * (q11EdgeS000G036082E0AtanDown ^ 2)) = N3.frac (179961701156193039260230400926274498401) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (179961701156193039260230400926274498401 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (179961701156193039260230400926274498401 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082E0AtanP1 * (q11EdgeS000G036082E0AtanDown ^ 2)) = q11EdgeS000G036082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082E0AtanDown ^ 2) 1 q11EdgeS000G036082E0AtanP1 q11EdgeS000G036082E0AtanP2 q11EdgeS000G036082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b7c64394f7d2f593 : q11EdgeS000G036082E0AtanP3 = N3.frac (2414182707335665299096738315037567028286902849977618707601) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G036082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082E0AtanP3_exact : (q11EdgeS000G036082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G036082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G036082E0AtanP3 = N3.frac (2414182707335665299096738315037567028286902849977618707601) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b7c64394f7d2f593
  have hBridge2 : q11EdgeS000G036082E0AtanP2 = N3.frac (179961701156193039260230400926274498401) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4b4dfa4c33ff3759
  have hBridge3 : q11EdgeS000G036082E0AtanDown = N3.frac (3662646649) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3662646649 : Int) * (3662646649 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13414980475430929201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanDown) = N3.frac (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082E0AtanDown ^ 2) = (q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanDown) := pow_two q11EdgeS000G036082E0AtanDown
  have hBridge10 : (q11EdgeS000G036082E0AtanDown ^ 2) = N3.frac (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (179961701156193039260230400926274498401 : Int) * (13414980475430929201 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (2414182707335665299096738315037567028286902849977618707601 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082E0AtanP2 * (q11EdgeS000G036082E0AtanDown ^ 2)) = N3.frac (2414182707335665299096738315037567028286902849977618707601) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2414182707335665299096738315037567028286902849977618707601 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (2414182707335665299096738315037567028286902849977618707601 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082E0AtanP2 * (q11EdgeS000G036082E0AtanDown ^ 2)) = q11EdgeS000G036082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082E0AtanDown ^ 2) 2 q11EdgeS000G036082E0AtanP2 q11EdgeS000G036082E0AtanP3 q11EdgeS000G036082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ffe200180d9178ff : q11EdgeS000G036082E0AtanP4 = N3.frac (32386213883030931083657954718556544039777799475155228593367627188024151556801) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G036082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082E0AtanP4_exact : (q11EdgeS000G036082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G036082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G036082E0AtanP4 = N3.frac (32386213883030931083657954718556544039777799475155228593367627188024151556801) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ffe200180d9178ff
  have hBridge2 : q11EdgeS000G036082E0AtanP3 = N3.frac (2414182707335665299096738315037567028286902849977618707601) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b7c64394f7d2f593
  have hBridge3 : q11EdgeS000G036082E0AtanDown = N3.frac (3662646649) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3662646649 : Int) * (3662646649 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13414980475430929201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanDown) = N3.frac (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082E0AtanDown ^ 2) = (q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanDown) := pow_two q11EdgeS000G036082E0AtanDown
  have hBridge10 : (q11EdgeS000G036082E0AtanDown ^ 2) = N3.frac (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2414182707335665299096738315037567028286902849977618707601 : Int) * (13414980475430929201 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (32386213883030931083657954718556544039777799475155228593367627188024151556801 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082E0AtanP3 * (q11EdgeS000G036082E0AtanDown ^ 2)) = N3.frac (32386213883030931083657954718556544039777799475155228593367627188024151556801) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32386213883030931083657954718556544039777799475155228593367627188024151556801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (32386213883030931083657954718556544039777799475155228593367627188024151556801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082E0AtanP3 * (q11EdgeS000G036082E0AtanDown ^ 2)) = q11EdgeS000G036082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082E0AtanDown ^ 2) 3 q11EdgeS000G036082E0AtanP3 q11EdgeS000G036082E0AtanP4 q11EdgeS000G036082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0687bb3728f86c48 : q11EdgeS000G036082E0AtanP5 = N3.frac (434460426913990039580371680718036945061258554694055398519555295233135412446327392859550161046001) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G036082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082E0AtanP5_exact : (q11EdgeS000G036082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G036082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G036082E0AtanP5 = N3.frac (434460426913990039580371680718036945061258554694055398519555295233135412446327392859550161046001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_0687bb3728f86c48
  have hBridge2 : q11EdgeS000G036082E0AtanP4 = N3.frac (32386213883030931083657954718556544039777799475155228593367627188024151556801) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ffe200180d9178ff
  have hBridge3 : q11EdgeS000G036082E0AtanDown = N3.frac (3662646649) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3662646649 : Int) * (3662646649 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13414980475430929201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanDown) = N3.frac (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082E0AtanDown ^ 2) = (q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanDown) := pow_two q11EdgeS000G036082E0AtanDown
  have hBridge10 : (q11EdgeS000G036082E0AtanDown ^ 2) = N3.frac (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32386213883030931083657954718556544039777799475155228593367627188024151556801 : Int) * (13414980475430929201 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (434460426913990039580371680718036945061258554694055398519555295233135412446327392859550161046001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082E0AtanP4 * (q11EdgeS000G036082E0AtanDown ^ 2)) = N3.frac (434460426913990039580371680718036945061258554694055398519555295233135412446327392859550161046001) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (434460426913990039580371680718036945061258554694055398519555295233135412446327392859550161046001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (434460426913990039580371680718036945061258554694055398519555295233135412446327392859550161046001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082E0AtanP4 * (q11EdgeS000G036082E0AtanDown ^ 2)) = q11EdgeS000G036082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082E0AtanDown ^ 2) 4 q11EdgeS000G036082E0AtanP4 q11EdgeS000G036082E0AtanP5 q11EdgeS000G036082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a8450efe9d33f607 : q11EdgeS000G036082E0AtanP6 = N3.frac (5828278144398562569951327913553727541980281957171201814736902283569140677248688112678821146504588047949449535175201) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G036082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082E0AtanP6_exact : (q11EdgeS000G036082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G036082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G036082E0AtanP6 = N3.frac (5828278144398562569951327913553727541980281957171201814736902283569140677248688112678821146504588047949449535175201) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_a8450efe9d33f607
  have hBridge2 : q11EdgeS000G036082E0AtanP5 = N3.frac (434460426913990039580371680718036945061258554694055398519555295233135412446327392859550161046001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_0687bb3728f86c48
  have hBridge3 : q11EdgeS000G036082E0AtanDown = N3.frac (3662646649) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3662646649 : Int) * (3662646649 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13414980475430929201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanDown) = N3.frac (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082E0AtanDown ^ 2) = (q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanDown) := pow_two q11EdgeS000G036082E0AtanDown
  have hBridge10 : (q11EdgeS000G036082E0AtanDown ^ 2) = N3.frac (13414980475430929201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (434460426913990039580371680718036945061258554694055398519555295233135412446327392859550161046001 : Int) * (13414980475430929201 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (5828278144398562569951327913553727541980281957171201814736902283569140677248688112678821146504588047949449535175201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082E0AtanP5 * (q11EdgeS000G036082E0AtanDown ^ 2)) = N3.frac (5828278144398562569951327913553727541980281957171201814736902283569140677248688112678821146504588047949449535175201) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5828278144398562569951327913553727541980281957171201814736902283569140677248688112678821146504588047949449535175201 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (5828278144398562569951327913553727541980281957171201814736902283569140677248688112678821146504588047949449535175201 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082E0AtanP5 * (q11EdgeS000G036082E0AtanDown ^ 2)) = q11EdgeS000G036082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082E0AtanDown ^ 2) 5 q11EdgeS000G036082E0AtanP5 q11EdgeS000G036082E0AtanP6 q11EdgeS000G036082E0AtanP5_exact hBridge19
def q11EdgeS000G036082E0AtanSeries : QI := ⟨((7493020324547101894325795839787828632001031514489061257209886510093774724161568097193021400856221874230792268454885717891920938321451723969245418271 : Rat) / (45045 * 2 ^ 481)), ((7493020324802886662722914490810131869751404715972318612628623490601196102162279459801411103502053351063572414966480244083372287897919859576611859681 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G036082E0AtanShifted : QI := ⟨((7493020324547101894325795839787828632001031514489061257209886510093774724161568097193021400856221874230792268454885717891920938321451723969245418271 : Rat) / (45045 * 2 ^ 481)), ((7493020324802886662722914490810131869751404715972318612628623490601196102162279459801411103502053351063572414966480244083372287897919859576611859681 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G036082E0AtanPositive : QI := ⟨((8283140383157104714231682551548005800270988535470371811174117738631533998699035122723787835725160729181674469352604681258246603266157629940911103079914657916919139 : Rat) / (859165191650390625 * 2 ^ 481)), ((8283140383161983421541468590624088829796291683237316488867354910069195315244621110102320977860727343340609482754333206126265619354645364714368076767176914694038173 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS000G036082E0AtanValue : QI := ⟨((1697814586431 : Rat) / 1099511627776), ((1697814586433 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_81d1fe72aa5b9e88 : q11EdgeS000G036082E0AtanSeries.lo = N3.frac (7493020324547101894325795839787828632001031514489061257209886510093774724161568097193021400856221874230792268454885717891920938321451723969245418271) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G036082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_82ba1cd8f9c90cc9 : q11EdgeS000G036082E0AtanSeries.hi = N3.frac (7493020324802886662722914490810131869751404715972318612628623490601196102162279459801411103502053351063572414966480244083372287897919859576611859681) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G036082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082E0AtanSeries_exact : atser q11EdgeS000G036082E0AtanRatio = q11EdgeS000G036082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G036082E0AtanRatio q11EdgeS000G036082E0AtanDown q11EdgeS000G036082E0AtanUp q11EdgeS000G036082E0AtanH0 q11EdgeS000G036082E0AtanP6 q11EdgeS000G036082E0AtanSeries
    q11EdgeS000G036082E0AtanDown_exact q11EdgeS000G036082E0AtanUp_exact q11EdgeS000G036082E0AtanH0_exact q11EdgeS000G036082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082E0AtanDown = N3.frac (3662646649) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G036082E0AtanUp = N3.frac (29301173193) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G036082E0AtanH0 = N3.frac (8331033037415875209974627271282098103438983530787033372287748831696539249463083450741335049405631825502924478858357) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_79b7cfd144c6847f
  have hBridge7 : q11EdgeS000G036082E0AtanP6 = N3.frac (5828278144398562569951327913553727541980281957171201814736902283569140677248688112678821146504588047949449535175201) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_a8450efe9d33f607
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (3662646649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3662646649 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G036082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (3662646649 : Int) * (8331033037415875209974627271282098103438983530787033372287748831696539249463083450741335049405631825502924478858357 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (30513630237199546957215739950185390552250048405003316113660892722166994466942937650065107384491786847406039082190632611695693 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanH0) = N3.frac (30513630237199546957215739950185390552250048405003316113660892722166994466942937650065107384491786847406039082190632611695693) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3662646649 : Int) * (5828278144398562569951327913553727541980281957171201814736902283569140677248688112678821146504588047949449535175201 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (21346923415021333317249059275677721863093086534508263846048833965554960861334498055549218685515367476947502661404057570551449 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanP6) = N3.frac (21346923415021333317249059275677721863093086534508263846048833965554960861334498055549218685515367476947502661404057570551449) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (21346923415021333317249059275677721863093086534508263846048833965554960861334498055549218685515367476947502661404057570551449 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (21346923415021333317249059275677721863093086534508263846048833965554960861334498055549218685515367476947502661404057570551449 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanP6) / (13 : Rat)) = N3.frac (21346923415021333317249059275677721863093086534508263846048833965554960861334498055549218685515367476947502661404057570551449) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((30513630237199546957215739950185390552250048405003316113660892722166994466942937650065107384491786847406039082190632611695693 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (21346923415021333317249059275677721863093086534508263846048833965554960861334498055549218685515367476947502661404057570551449 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (7493020324547101894325795839787828632001031514489061257209886510093774724161568097193021400856221874230792268454885717891920938321451723969245418271 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanH0) - ((q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanP6) / (13 : Rat))) = N3.frac (7493020324547101894325795839787828632001031514489061257209886510093774724161568097193021400856221874230792268454885717891920938321451723969245418271) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((30513630237199546957215739950185390552250048405003316113660892722166994466942937650065107384491786847406039082190632611695693 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (21346923415021333317249059275677721863093086534508263846048833965554960861334498055549218685515367476947502661404057570551449 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (7493020324547101894473730019053926471889567495269507869721121599777916992614686516574317279625269945755748353945507214507167131764981842933166959841 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanH0) + ((q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanP6) / (13 : Rat))) = N3.frac (7493020324547101894473730019053926471889567495269507869721121599777916992614686516574317279625269945755748353945507214507167131764981842933166959841) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((29301173193 : Int) * 137438953472 - (3662646649 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G036082E0AtanUp - q11EdgeS000G036082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((7493020324547101894473730019053926471889567495269507869721121599777916992614686516574317279625269945755748353945507214507167131764981842933166959841 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (7493020324802886662722914490810131869751404715972318612628623490601196102162279459801411103502053351063572414966480244083372287897919859576611859681 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanH0) + ((q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G036082E0AtanUp - q11EdgeS000G036082E0AtanDown)) = N3.frac (7493020324802886662722914490810131869751404715972318612628623490601196102162279459801411103502053351063572414966480244083372287897919859576611859681) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G036082E0AtanSeries.lo = N3.frac (7493020324547101894325795839787828632001031514489061257209886510093774724161568097193021400856221874230792268454885717891920938321451723969245418271) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_81d1fe72aa5b9e88
  have hBridge52 : q11EdgeS000G036082E0AtanSeries.hi = N3.frac (7493020324802886662722914490810131869751404715972318612628623490601196102162279459801411103502053351063572414966480244083372287897919859576611859681) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_82ba1cd8f9c90cc9
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (7493020324547101894325795839787828632001031514489061257209886510093774724161568097193021400856221874230792268454885717891920938321451723969245418271 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (7493020324547101894325795839787828632001031514489061257209886510093774724161568097193021400856221874230792268454885717891920938321451723969245418271 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanH0) - ((q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanP6) / (13 : Rat))) = q11EdgeS000G036082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (7493020324802886662722914490810131869751404715972318612628623490601196102162279459801411103502053351063572414966480244083372287897919859576611859681 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (7493020324802886662722914490810131869751404715972318612628623490601196102162279459801411103502053351063572414966480244083372287897919859576611859681 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanH0) + ((q11EdgeS000G036082E0AtanDown * q11EdgeS000G036082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G036082E0AtanUp - q11EdgeS000G036082E0AtanDown)) = q11EdgeS000G036082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c3c74e77f402c904 : q11EdgeS000G036082E0AtanShifted.lo = N3.frac (7493020324547101894325795839787828632001031514489061257209886510093774724161568097193021400856221874230792268454885717891920938321451723969245418271) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G036082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b0557a7b45a79c11 : q11EdgeS000G036082E0AtanShifted.hi = N3.frac (7493020324802886662722914490810131869751404715972318612628623490601196102162279459801411103502053351063572414966480244083372287897919859576611859681) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G036082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082E0AtanShifted_exact : atanS q11EdgeS000G036082E0AtanReduced = q11EdgeS000G036082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G036082E0AtanReduced q11EdgeS000G036082E0AtanRatio q11EdgeS000G036082E0AtanIndex q11EdgeS000G036082E0AtanSeries q11EdgeS000G036082E0AtanShifted
    q11EdgeS000G036082E0AtanIndex_exact q11EdgeS000G036082E0AtanRatio_exact q11EdgeS000G036082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082E0AtanSeries.lo = N3.frac (7493020324547101894325795839787828632001031514489061257209886510093774724161568097193021400856221874230792268454885717891920938321451723969245418271) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_81d1fe72aa5b9e88
  have hBridge5 : q11EdgeS000G036082E0AtanSeries.hi = N3.frac (7493020324802886662722914490810131869751404715972318612628623490601196102162279459801411103502053351063572414966480244083372287897919859576611859681) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_82ba1cd8f9c90cc9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (7493020324547101894325795839787828632001031514489061257209886510093774724161568097193021400856221874230792268454885717891920938321451723969245418271 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (7493020324547101894325795839787828632001031514489061257209886510093774724161568097193021400856221874230792268454885717891920938321451723969245418271 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G036082E0AtanSeries.lo) = N3.frac (7493020324547101894325795839787828632001031514489061257209886510093774724161568097193021400856221874230792268454885717891920938321451723969245418271) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (7493020324802886662722914490810131869751404715972318612628623490601196102162279459801411103502053351063572414966480244083372287897919859576611859681 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (7493020324802886662722914490810131869751404715972318612628623490601196102162279459801411103502053351063572414966480244083372287897919859576611859681 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G036082E0AtanSeries.hi) = N3.frac (7493020324802886662722914490810131869751404715972318612628623490601196102162279459801411103502053351063572414966480244083372287897919859576611859681) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G036082E0AtanShifted.lo = N3.frac (7493020324547101894325795839787828632001031514489061257209886510093774724161568097193021400856221874230792268454885717891920938321451723969245418271) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c3c74e77f402c904
  have hBridge17 : q11EdgeS000G036082E0AtanShifted.hi = N3.frac (7493020324802886662722914490810131869751404715972318612628623490601196102162279459801411103502053351063572414966480244083372287897919859576611859681) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b0557a7b45a79c11
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (7493020324547101894325795839787828632001031514489061257209886510093774724161568097193021400856221874230792268454885717891920938321451723969245418271 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (7493020324547101894325795839787828632001031514489061257209886510093774724161568097193021400856221874230792268454885717891920938321451723969245418271 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G036082E0AtanSeries.lo) = q11EdgeS000G036082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (7493020324802886662722914490810131869751404715972318612628623490601196102162279459801411103502053351063572414966480244083372287897919859576611859681 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (7493020324802886662722914490810131869751404715972318612628623490601196102162279459801411103502053351063572414966480244083372287897919859576611859681 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G036082E0AtanSeries.hi) = q11EdgeS000G036082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G036082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_456ea1922ce64f19 : q11EdgeS000G036082E0AtanPositive.lo = N3.frac (8283140383157104714231682551548005800270988535470371811174117738631533998699035122723787835725160729181674469352604681258246603266157629940911103079914657916919139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G036082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f20ea8d03221f0ed : q11EdgeS000G036082E0AtanPositive.hi = N3.frac (8283140383161983421541468590624088829796291683237316488867354910069195315244621110102320977860727343340609482754333206126265619354645364714368076767176914694038173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G036082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082E0AtanPositive_exact : atanP q11EdgeS000G036082E0AtanMagnitude = q11EdgeS000G036082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G036082E0AtanMagnitude q11EdgeS000G036082E0AtanReduced q11EdgeS000G036082E0AtanShifted q11EdgeS000G036082E0AtanPositive
    q11EdgeS000G036082E0AtanReduced_exact q11EdgeS000G036082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082E0AtanMagnitude = N3.frac (481256444493095870201) (12825128970000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12825128970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12825128969999999999 rfl
  have hInt7 : (1 : Int) * 12825128970000000000 < (481256444493095870201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 468431315523095870200 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G036082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G036082E0AtanShifted.lo = N3.frac (7493020324547101894325795839787828632001031514489061257209886510093774724161568097193021400856221874230792268454885717891920938321451723969245418271) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c3c74e77f402c904
  have hBridge24 : q11EdgeS000G036082E0AtanShifted.hi = N3.frac (7493020324802886662722914490810131869751404715972318612628623490601196102162279459801411103502053351063572414966480244083372287897919859576611859681) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b0557a7b45a79c11
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (7493020324802886662722914490810131869751404715972318612628623490601196102162279459801411103502053351063572414966480244083372287897919859576611859681 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8283140383157104714231682551548005800270988535470371811174117738631533998699035122723787835725160729181674469352604681258246603266157629940911103079914657916919139 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G036082E0AtanShifted.hi) = N3.frac (8283140383157104714231682551548005800270988535470371811174117738631533998699035122723787835725160729181674469352604681258246603266157629940911103079914657916919139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (7493020324547101894325795839787828632001031514489061257209886510093774724161568097193021400856221874230792268454885717891920938321451723969245418271 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8283140383161983421541468590624088829796291683237316488867354910069195315244621110102320977860727343340609482754333206126265619354645364714368076767176914694038173 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G036082E0AtanShifted.lo) = N3.frac (8283140383161983421541468590624088829796291683237316488867354910069195315244621110102320977860727343340609482754333206126265619354645364714368076767176914694038173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G036082E0AtanPositive.lo = N3.frac (8283140383157104714231682551548005800270988535470371811174117738631533998699035122723787835725160729181674469352604681258246603266157629940911103079914657916919139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_456ea1922ce64f19
  have hBridge46 : q11EdgeS000G036082E0AtanPositive.hi = N3.frac (8283140383161983421541468590624088829796291683237316488867354910069195315244621110102320977860727343340609482754333206126265619354645364714368076767176914694038173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f20ea8d03221f0ed
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8283140383157104714231682551548005800270988535470371811174117738631533998699035122723787835725160729181674469352604681258246603266157629940911103079914657916919139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8283140383157104714231682551548005800270988535470371811174117738631533998699035122723787835725160729181674469352604681258246603266157629940911103079914657916919139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G036082E0AtanShifted.hi) = q11EdgeS000G036082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8283140383161983421541468590624088829796291683237316488867354910069195315244621110102320977860727343340609482754333206126265619354645364714368076767176914694038173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8283140383161983421541468590624088829796291683237316488867354910069195315244621110102320977860727343340609482754333206126265619354645364714368076767176914694038173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G036082E0AtanShifted.lo) = q11EdgeS000G036082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G036082E0AtanValue_exact : atanI q11EdgeS000G036082E0AtanArgument = q11EdgeS000G036082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G036082E0AtanArgument q11EdgeS000G036082E0AtanMagnitude q11EdgeS000G036082E0AtanPositive q11EdgeS000G036082E0AtanValue
    q11EdgeS000G036082E0AtanMagnitude_exact q11EdgeS000G036082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082E0AtanArgument = N3.frac (481256444493095870201) (12825128970000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12825128970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12825128969999999999 rfl
  have hInt7 : (0 : Int) * 12825128970000000000 ≤ (481256444493095870201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 481256444493095870201 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G036082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G036082E0AtanPositive.lo = N3.frac (8283140383157104714231682551548005800270988535470371811174117738631533998699035122723787835725160729181674469352604681258246603266157629940911103079914657916919139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_456ea1922ce64f19
  have hBridge10 : q11EdgeS000G036082E0AtanPositive.hi = N3.frac (8283140383161983421541468590624088829796291683237316488867354910069195315244621110102320977860727343340609482754333206126265619354645364714368076767176914694038173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f20ea8d03221f0ed
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1697814586431 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8283140383157104714231682551548005800270988535470371811174117738631533998699035122723787835725160729181674469352604681258246603266157629940911103079914657916919139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2703182239544803693221410627649768777682053668996615741615915282718723520395892152601640745795690779932401692802653175109181550839138250731911737393967892858404864 rfl
  have hInt13 : (8283140383157104714231682551548005800270988535470371811174117738631533998699035122723787835725160729181674469352604681258246603266157629940911103079914657916919139 : Int) * 1099511627776 < ((1697814586431 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2661013143488333439903285997717707733031355882102918311822299028740812840349970516706799974285447672250154616415324780835850723959199335160645062606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS000G036082E0AtanPositive.lo) = N3.frac (1697814586431) 1099511627776 := root129_rdn_cert (1697814586431 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1697814586433 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8283140383161983421541468590624088829796291683237316488867354910069195315244621110102320977860727343340609482754333206126265619354645364714368076767176914694038173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2703182272137184278920308905777824848058646174527960842430669236883637449997195671934020823686118087684750773271559163139230991015436402419879643411404597911093247 rfl
  have hInt17 : (8283140383161983421541468590624088829796291683237316488867354910069195315244621110102320977860727343340609482754333206126265619354645364714368076767176914694038173 : Int) * 1099511627776 ≤ (1697814586433 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2661013110895952854204387719589651662654763376571573211007545074575898910748666997374419896395020364497805535946418792805801283782901183472677156588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS000G036082E0AtanPositive.hi) = N3.frac (1697814586433) 1099511627776 := root129_rup_cert (1697814586433 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G036082E0AtanValue.lo = N3.frac (1697814586431) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G036082E0AtanValue.hi = N3.frac (1697814586433) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1697814586431 : Int) * 1099511627776 = (1697814586431 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G036082E0AtanPositive.lo) = q11EdgeS000G036082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1697814586433 : Int) * 1099511627776 = (1697814586433 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G036082E0AtanPositive.hi) = q11EdgeS000G036082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G036082E0 : EV := ⟨⟨((-26831654669 : Rat) / 137438953472), ((-107326618545 : Rat) / 549755813888)⟩, ⟨((1929981654953 : Rat) / 2199023255552), ((964990827585 : Rat) / 1099511627776)⟩, ⟨((1697814586431 : Rat) / 1099511627776), ((1697814586433 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G036082E0AtU_exact : edge q11EdgeS000G036082E0U q11EdgeS000G036082Y = q11EdgeS000G036082E0 := by
  refine q11Edge082_exact q11EdgeS000G036082E0U q11EdgeS000G036082Y q11EdgeS000G036082E0LogArgument q11EdgeS000G036082E0AtanArgument q11EdgeS000G036082E0LogValue q11EdgeS000G036082E0AtanValue q11EdgeS000G036082E0
    q11EdgeS000G036082E0LogArgument_exact q11EdgeS000G036082E0AtanArgument_exact q11EdgeS000G036082E0LogValue_exact q11EdgeS000G036082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082E0U = N3.frac (481256444493095870201) (200156827609215245000) := rfl
  have hBridge5 : q11EdgeS000G036082Y = N3.frac (2565025794000000) (40031365521843049) := rfl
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
  have hInt17 : 0 < (200156827609215245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200156827609215244999 rfl
  have hInt18 : (0 : Int) * 200156827609215245000 ≤ (481256444493095870201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 481256444493095870201 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G036082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40031365521843049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40031365521843048 rfl
  have hInt22 : (0 : Int) * 40031365521843049 ≤ (2565025794000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2565025794000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G036082E0LogValue.lo = N3.frac (1929981654953) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G036082E0LogValue.hi = N3.frac (964990827585) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1929981654953 : Int) * (2199023255552 : Int) = (1929981654953 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082E0LogValue.lo) = N3.frac (1929981654953) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (964990827585 : Int) * (1099511627776 : Int) = (964990827585 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082E0LogValue.hi) = N3.frac (964990827585) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G036082E0AtanValue.lo = N3.frac (1697814586431) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G036082E0AtanValue.hi = N3.frac (1697814586433) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1929981654953 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-269041600599 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082E0LogValue.lo) - (1 : Rat)) = N3.frac (-269041600599) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (481256444493095870201 : Int) * (-269041600599 : Int) * (440149518670176944895809290240000 : Int) = (-129478004125006312123633787850399 : Int) * 200156827609215245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082E0LogValue.lo) - (1 : Rat))) = N3.frac (-129478004125006312123633787850399) (440149518670176944895809290240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2565025794000000 : Int) * (1697814586431 : Int) * (343866811461075738199851008 : Int) = (34022954747069979696984375 : Int) * 40031365521843049 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G036082Y * q11EdgeS000G036082E0AtanValue.lo) = N3.frac (34022954747069979696984375) (343866811461075738199851008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-129478004125006312123633787850399 : Int) * 343866811461075738199851008 + (34022954747069979696984375 : Int) * 440149518670176944895809290240000) * (440149518670176944895809290240000 : Int) = (-85928622048756738111493787850399 : Int) * 440149518670176944895809290240000 * 343866811461075738199851008 := rfl
  have hBridge57 : ((q11EdgeS000G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082E0AtanValue.lo)) = N3.frac (-85928622048756738111493787850399) (440149518670176944895809290240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((964990827585 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-134520800191 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082E0LogValue.hi) - (1 : Rat)) = N3.frac (-134520800191) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (220074759335088472447904645120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (481256444493095870201 : Int) * (-134520800191 : Int) * (220074759335088472447904645120000 : Int) = (-64739002010286831834315992008391 : Int) * 200156827609215245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082E0LogValue.hi) - (1 : Rat))) = N3.frac (-64739002010286831834315992008391) (220074759335088472447904645120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2565025794000000 : Int) * (1697814586433 : Int) * (343866811461075738199851008 : Int) = (34022954747110058225015625 : Int) * 40031365521843049 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G036082Y * q11EdgeS000G036082E0AtanValue.hi) = N3.frac (34022954747110058225015625) (343866811461075738199851008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (220074759335088472447904645120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (220074759335088472447904645120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-64739002010286831834315992008391 : Int) * 343866811461075738199851008 + (34022954747110058225015625 : Int) * 220074759335088472447904645120000) * (220074759335088472447904645120000 : Int) = (-42964310972136394570305992008391 : Int) * 220074759335088472447904645120000 * 343866811461075738199851008 := rfl
  have hBridge77 : ((q11EdgeS000G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082E0AtanValue.hi)) = N3.frac (-42964310972136394570305992008391) (220074759335088472447904645120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (440149518670176944895809290240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-214653237352 : Int) * 440149518670176944895809290240000 ≤ (-85928622048756738111493787850399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100841998541705633709160583397376 rfl
  have hInt80 : (-85928622048756738111493787850399 : Int) * 1099511627776 < ((-214653237352 : Int)+1) * 440149518670176944895809290240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 339307520128471311186648706842623 rfl
  have hBridge81 : (rdn ((q11EdgeS000G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082E0AtanValue.lo))) = N3.frac (-214653237352) 1099511627776 := root129_rdn_cert (-214653237352 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (220074759335088472447904645120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-214653237090 : Int)-1) * 220074759335088472447904645120000 < (-42964310972136394570305992008391 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51567217532147587551140285251583 rfl
  have hInt84 : (-42964310972136394570305992008391 : Int) * 1099511627776 ≤ (-214653237090 : Int) * 220074759335088472447904645120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168507541802940884896764359868416 rfl
  have hBridge85 : (rup ((q11EdgeS000G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082E0AtanValue.hi))) = N3.frac (-214653237090) 1099511627776 := root129_rup_cert (-214653237090 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G036082E0.g.lo = N3.frac (-26831654669) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-214653237352 : Int) * 137438953472 = (-26831654669 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082E0AtanValue.lo))) = q11EdgeS000G036082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G036082E0.g.hi = N3.frac (-107326618545) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-214653237090 : Int) * 549755813888 = (-107326618545 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082E0AtanValue.hi))) = q11EdgeS000G036082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G036082E0.l.lo = N3.frac (1929981654953) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1929981654953 : Int) * 2199023255552 = (1929981654953 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082E0LogValue.lo) = q11EdgeS000G036082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G036082E0.l.hi = N3.frac (964990827585) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (964990827585 : Int) * 1099511627776 = (964990827585 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082E0LogValue.hi) = q11EdgeS000G036082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G036082E0.a.lo = N3.frac (1697814586431) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1697814586431 : Int) * 1099511627776 = (1697814586431 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G036082E0AtanValue.lo = q11EdgeS000G036082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G036082E0.a.hi = N3.frac (1697814586433) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1697814586433 : Int) * 1099511627776 = (1697814586433 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G036082E0AtanValue.hi = q11EdgeS000G036082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G036082E0_exact : edge (q11EdgeS000G036082X) q11EdgeS000G036082Y = q11EdgeS000G036082E0 := by
  rw [q11EdgeS000G036082E0U_exact]
  exact q11EdgeS000G036082E0AtU_exact

end Li2Lean.P0.Q11Data
end
