/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G010.Coordinates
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
def q11EdgeS001G010082E2U : Rat := ((125990919071724405449 : Rat) / 312969296311169005000)
def q11EdgeS001G010082E2LogArgument : Rat := ((16642785683975739494796875599012540891601 : Rat) / 97949780433508304960567109672690025000000)
def q11EdgeS001G010082E2AtanArgument : Rat := ((125990919071724405449 : Rat) / 27732183387500000000)
theorem q11EdgeS001G010082E2U_exact : q11EdgeS001G010082X - 2 = q11EdgeS001G010082E2U := by
  have hBridge1 : q11EdgeS001G010082X = N3.frac (751929511694062415449) (312969296311169005000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751929511694062415449 : Int) * 1 - (2 : Int) * 312969296311169005000) * (312969296311169005000 : Int) = (125990919071724405449 : Int) * 312969296311169005000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G010082X - (2 : Rat)) = N3.frac (125990919071724405449) (312969296311169005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G010082E2U = N3.frac (125990919071724405449) (312969296311169005000) := rfl
  have hInt9 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (125990919071724405449 : Int) * 312969296311169005000 = (125990919071724405449 : Int) * 312969296311169005000 := rfl
  have hBridge12 : (q11EdgeS001G010082X - (2 : Rat)) = q11EdgeS001G010082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G010082E2LogArgument_exact : q11EdgeS001G010082E2U ^ 2 + q11EdgeS001G010082Y ^ 2 = q11EdgeS001G010082E2LogArgument := by
  have hBridge1 : q11EdgeS001G010082E2U = N3.frac (125990919071724405449) (312969296311169005000) := rfl
  have hInt2 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125990919071724405449 : Int) * (125990919071724405449 : Int) * (97949780433508304960567109672690025000000 : Int) = (15873711688537808519640625599012540891601 : Int) * 312969296311169005000 * 312969296311169005000 := rfl
  have hBridge6 : (q11EdgeS001G010082E2U * q11EdgeS001G010082E2U) = N3.frac (15873711688537808519640625599012540891601) (97949780433508304960567109672690025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082E2U ^ 2) = (q11EdgeS001G010082E2U * q11EdgeS001G010082E2U) := pow_two q11EdgeS001G010082E2U
  have hBridge8 : (q11EdgeS001G010082E2U ^ 2) = N3.frac (15873711688537808519640625599012540891601) (97949780433508304960567109672690025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
  have hInt10 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3917991217340332198422684386907601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5546436677500000 : Int) * (5546436677500000 : Int) * (3917991217340332198422684386907601 : Int) = (30762959817517239006250000000000 : Int) * 62593859262233801 * 62593859262233801 := rfl
  have hBridge14 : (q11EdgeS001G010082Y * q11EdgeS001G010082Y) = N3.frac (30762959817517239006250000000000) (3917991217340332198422684386907601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G010082Y ^ 2) = (q11EdgeS001G010082Y * q11EdgeS001G010082Y) := pow_two q11EdgeS001G010082Y
  have hBridge16 : (q11EdgeS001G010082Y ^ 2) = N3.frac (30762959817517239006250000000000) (3917991217340332198422684386907601) := hBridge15.trans hBridge14
  have hInt17 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3917991217340332198422684386907601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((15873711688537808519640625599012540891601 : Int) * 3917991217340332198422684386907601 + (30762959817517239006250000000000 : Int) * 97949780433508304960567109672690025000000) * (97949780433508304960567109672690025000000 : Int) = (16642785683975739494796875599012540891601 : Int) * 97949780433508304960567109672690025000000 * 3917991217340332198422684386907601 := rfl
  have hBridge21 : ((q11EdgeS001G010082E2U ^ 2) + (q11EdgeS001G010082Y ^ 2)) = N3.frac (16642785683975739494796875599012540891601) (97949780433508304960567109672690025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G010082E2LogArgument = N3.frac (16642785683975739494796875599012540891601) (97949780433508304960567109672690025000000) := rfl
  have hInt23 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16642785683975739494796875599012540891601 : Int) * 97949780433508304960567109672690025000000 = (16642785683975739494796875599012540891601 : Int) * 97949780433508304960567109672690025000000 := rfl
  have hBridge26 : ((q11EdgeS001G010082E2U ^ 2) + (q11EdgeS001G010082Y ^ 2)) = q11EdgeS001G010082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G010082E2AtanArgument_exact : q11EdgeS001G010082E2U / q11EdgeS001G010082Y = q11EdgeS001G010082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G010082E2U = N3.frac (125990919071724405449) (312969296311169005000) := rfl
  have hBridge2 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5546436677500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (125990919071724405449 : Int) * 62593859262233801 * (27732183387500000000 : Int) = (125990919071724405449 : Int) * 312969296311169005000 * (5546436677500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G010082E2U / q11EdgeS001G010082Y) = N3.frac (125990919071724405449) (27732183387500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G010082E2AtanArgument = N3.frac (125990919071724405449) (27732183387500000000) := rfl
  have hInt10 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (125990919071724405449 : Int) * 27732183387500000000 = (125990919071724405449 : Int) * 27732183387500000000 := rfl
  have hBridge13 : (q11EdgeS001G010082E2U / q11EdgeS001G010082Y) = q11EdgeS001G010082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G010082E2LogK : Int := -2
def q11EdgeS001G010082E2LogDown : Rat := ((747278301069 : Rat) / 1099511627776)
def q11EdgeS001G010082E2LogUp : Rat := ((373639150535 : Rat) / 549755813888)
def q11EdgeS001G010082E2LogY : Rat := ((-352233326707 : Rat) / 1846789928845)
theorem q11EdgeS001G010082E2LogK_exact : logRed q11EdgeS001G010082E2LogArgument = q11EdgeS001G010082E2LogK := by
  have hBridge1 : q11EdgeS001G010082E2LogArgument = N3.frac (16642785683975739494796875599012540891601) (97949780433508304960567109672690025000000) := rfl
  have hInt2 : (97949780433508304960567109672690025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-42346932772641392941686661421090811331599 : Int) * 16642785683975739494796875599012540891601 + (7195227221435397677894366698331859009421 : Int) * 97949780433508304960567109672690025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G010082E2LogArgument.num = (16642785683975739494796875599012540891601 : Int) ∧ q11EdgeS001G010082E2LogArgument.den = (97949780433508304960567109672690025000000 : Nat) := N3.canonical hInt2 (-42346932772641392941686661421090811331599) (7195227221435397677894366698331859009421) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 16642785683975739494796875599012540891601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (16642785683975739494796875599012540891601 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 16642785683975739494796875599012540891601 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97949780433508304960567109672690025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97949780433508304960567109672690025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97949780433508304960567109672690025000000 = 136 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12243722554188538120070888709086253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16642785683975739494796875599012540891601 : Int) * 8 * (12243722554188538120070888709086253125000 : Int) = (16642785683975739494796875599012540891601 : Int) * 97949780433508304960567109672690025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G010082E2LogArgument / pow2z (-3 : Int)) = N3.frac (16642785683975739494796875599012540891601) (12243722554188538120070888709086253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (12243722554188538120070888709086253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12243722554188538120070888709086253124999 rfl
  have hInt42 : (4 : Int) * 12243722554188538120070888709086253125000 < (16642785683975739494796875599012540891601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 953466835173066004107071960692610174802 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G010082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (133 : Int) - 136 = -3 := rfl
  have he : (Nat.log2 q11EdgeS001G010082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G010082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16642785683975739494796875599012540891601 : Int) - (Nat.log2 97949780433508304960567109672690025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS001G010082E2LogArgument (-3) he hBridge43
theorem q11EdgeS001G010082E2LogDown_exact : rdn (q11EdgeS001G010082E2LogArgument / pow2z q11EdgeS001G010082E2LogK) = q11EdgeS001G010082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G010082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G010082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G010082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G010082E2LogArgument = N3.frac (16642785683975739494796875599012540891601) (97949780433508304960567109672690025000000) := rfl
  have hInt11 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24487445108377076240141777418172506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (16642785683975739494796875599012540891601 : Int) * 4 * (24487445108377076240141777418172506250000 : Int) = (16642785683975739494796875599012540891601 : Int) * 97949780433508304960567109672690025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G010082E2LogArgument / pow2z q11EdgeS001G010082E2LogK) = N3.frac (16642785683975739494796875599012540891601) (24487445108377076240141777418172506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (24487445108377076240141777418172506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (747278301069 : Int) * 24487445108377076240141777418172506250000 ≤ (16642785683975739494796875599012540891601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6858738658810883607354256696193695459376 rfl
  have hInt19 : (16642785683975739494796875599012540891601 : Int) * 1099511627776 < ((747278301069 : Int)+1) * 24487445108377076240141777418172506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17628706449566192632787520721978810790623 rfl
  have hBridge20 : (rdn (q11EdgeS001G010082E2LogArgument / pow2z q11EdgeS001G010082E2LogK)) = N3.frac (747278301069) 1099511627776 := root129_rdn_cert (747278301069 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G010082E2LogDown = N3.frac (747278301069) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (747278301069 : Int) * 1099511627776 = (747278301069 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G010082E2LogArgument / pow2z q11EdgeS001G010082E2LogK)) = q11EdgeS001G010082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G010082E2LogUp_exact : rup (q11EdgeS001G010082E2LogArgument / pow2z q11EdgeS001G010082E2LogK) = q11EdgeS001G010082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS001G010082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G010082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G010082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G010082E2LogArgument = N3.frac (16642785683975739494796875599012540891601) (97949780433508304960567109672690025000000) := rfl
  have hInt18 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24487445108377076240141777418172506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16642785683975739494796875599012540891601 : Int) * 4 * (24487445108377076240141777418172506250000 : Int) = (16642785683975739494796875599012540891601 : Int) * 97949780433508304960567109672690025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G010082E2LogArgument / pow2z q11EdgeS001G010082E2LogK) = N3.frac (16642785683975739494796875599012540891601) (24487445108377076240141777418172506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (24487445108377076240141777418172506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((747278301070 : Int)-1) * 24487445108377076240141777418172506250000 < (16642785683975739494796875599012540891601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6858738658810883607354256696193695459375 rfl
  have hInt26 : (16642785683975739494796875599012540891601 : Int) * 1099511627776 ≤ (747278301070 : Int) * 24487445108377076240141777418172506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17628706449566192632787520721978810790624 rfl
  have hBridge27 : (rup (q11EdgeS001G010082E2LogArgument / pow2z q11EdgeS001G010082E2LogK)) = N3.frac (747278301070) 1099511627776 := root129_rup_cert (747278301070 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G010082E2LogUp = N3.frac (373639150535) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (747278301070 : Int) * 549755813888 = (373639150535 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G010082E2LogArgument / pow2z q11EdgeS001G010082E2LogK)) = q11EdgeS001G010082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G010082E2LogY_exact : logCoordinate q11EdgeS001G010082E2LogDown = q11EdgeS001G010082E2LogY := by
  have hBridge1 : q11EdgeS001G010082E2LogDown = N3.frac (747278301069) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((747278301069 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-352233326707 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G010082E2LogDown - (1 : Rat)) = N3.frac (-352233326707) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((747278301069 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1846789928845 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G010082E2LogDown + (1 : Rat)) = N3.frac (1846789928845) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1846789928845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1846789928845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-352233326707 : Int) * 1099511627776 * (1846789928845 : Int) = (-352233326707 : Int) * 1099511627776 * (1846789928845 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G010082E2LogDown - (1 : Rat)) / (q11EdgeS001G010082E2LogDown + (1 : Rat))) = N3.frac (-352233326707) (1846789928845) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G010082E2LogDown = ((q11EdgeS001G010082E2LogDown - (1 : Rat)) / (q11EdgeS001G010082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G010082E2LogDown = N3.frac (-352233326707) (1846789928845) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G010082E2LogY = N3.frac (-352233326707) (1846789928845) := rfl
  have hInt23 : (1846789928845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1846789928845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-352233326707 : Int) * 1846789928845 = (-352233326707 : Int) * 1846789928845 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G010082E2LogDown = q11EdgeS001G010082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G010082E2LogH0 : Rat := ((323786859295948477155989165137386263230476541569370572930776419596057942079112996266723228858743021183415269851112239101547612 : Rat) / 319821908061954200773463755046335195448372578614337210781291671724541693415734624979985513720332184270024734736792198173828125)
def q11EdgeS001G010082E2LogH1 : Rat := ((31957806373662758186029141448807123708650345811892968552895007810842254086466640769478518783597553063 : Rat) / 93772007774138812796092561766689544007194023903116147352655090866268279864192400891130675765395703125)
def q11EdgeS001G010082E2LogH2 : Rat := ((5645844717101331365990692006489198583297538118957944877089805971953295372512 : Rat) / 27494018453200460566778199880039432938088997732708841690013673112497414578125)
def q11EdgeS001G010082E2LogH3 : Rat := ((1185161777613855384423652016113844519850971233325663 : Rat) / 8061265495409402360374965854640621818722662236533125)
def q11EdgeS001G010082E2LogH4 : Rat := ((38633578302104243588548916 : Rat) / 337652671087048696140368475)
def q11EdgeS001G010082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G010082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G010082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G010082E2LogP1 : Rat := ((124068316443080199463849 : Rat) / 3410633041283320163034025)
def q11EdgeS001G010082E2LogP2 : Rat := ((15392947145020284597167759773492215667057894801 : Rat) / 11632417742293509899530975259221676506093307700625)
def q11EdgeS001G010082E2LogP3 : Rat := ((1909777037379984587163415023209960463855483728350745633897282844549049 : Rat) / 39673908301876566474427416854313756043418467146766005324695054996388765625)
def q11EdgeS001G010082E2LogP4 : Rat := ((236942821809388130489122297247727953951750529750015456939800988676244528691183446341982829601 : Rat) / 135313142531224838089599656228989240991621968114164714794596090716115843959873594359495924625390625)
def q11EdgeS001G010082E2LogP5 : Rat := ((29397096995163531089004583616398191812028576069058143549049422428174600648065735376364289109099346512476564126594249 : Rat) / 461503474836874748590856789388651075683077314017802612960016842315355978954884018730137826436265778167423859649050791015625)
def q11EdgeS001G010082E2LogP6 : Rat := ((3647248332503871047101618242136159996332911573962420528399388208776188833771715251223998883948568602047910603137254085228066832732166804401 : Rat) / 1574018999945710342454096764300781778344948327118253707776810981132353661653924609024173230344108974411073714497009604433081361996009763711181640625)
theorem q11EdgeS001G010082E2LogH6_exact : hsum (q11EdgeS001G010082E2LogY ^ 2) 6 0 = q11EdgeS001G010082E2LogH6 := by
  have hBridge1 : q11EdgeS001G010082E2LogY = N3.frac (-352233326707) (1846789928845) := rfl
  have hInt2 : (1846789928845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1846789928845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3410633041283320163034025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-352233326707 : Int) * (-352233326707 : Int) * (3410633041283320163034025 : Int) = (124068316443080199463849 : Int) * 1846789928845 * 1846789928845 := rfl
  have hBridge6 : (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogY) = N3.frac (124068316443080199463849) (3410633041283320163034025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082E2LogY ^ 2) = (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogY) := pow_two q11EdgeS001G010082E2LogY
  have hBridge8 : (q11EdgeS001G010082E2LogY ^ 2) = N3.frac (124068316443080199463849) (3410633041283320163034025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G010082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G010082E2LogH5_exact : hsum (q11EdgeS001G010082E2LogY ^ 2) 5 1 = q11EdgeS001G010082E2LogH5 := by
  have hBridge1 : q11EdgeS001G010082E2LogY = N3.frac (-352233326707) (1846789928845) := rfl
  have hInt2 : (1846789928845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1846789928845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3410633041283320163034025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-352233326707 : Int) * (-352233326707 : Int) * (3410633041283320163034025 : Int) = (124068316443080199463849 : Int) * 1846789928845 * 1846789928845 := rfl
  have hBridge6 : (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogY) = N3.frac (124068316443080199463849) (3410633041283320163034025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082E2LogY ^ 2) = (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogY) := pow_two q11EdgeS001G010082E2LogY
  have hBridge8 : (q11EdgeS001G010082E2LogY ^ 2) = N3.frac (124068316443080199463849) (3410633041283320163034025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3410633041283320163034025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124068316443080199463849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3410633041283320163034025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G010082E2LogY ^ 2) * q11EdgeS001G010082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G010082E2LogY ^ 2) * q11EdgeS001G010082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G010082E2LogY ^ 2) * q11EdgeS001G010082E2LogH6)) = q11EdgeS001G010082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082E2LogY ^ 2) 5 0 q11EdgeS001G010082E2LogH6 q11EdgeS001G010082E2LogH5 q11EdgeS001G010082E2LogH6_exact hBridge32
theorem q11EdgeS001G010082E2LogH4_exact : hsum (q11EdgeS001G010082E2LogY ^ 2) 4 2 = q11EdgeS001G010082E2LogH4 := by
  have hBridge1 : q11EdgeS001G010082E2LogY = N3.frac (-352233326707) (1846789928845) := rfl
  have hInt2 : (1846789928845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1846789928845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3410633041283320163034025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-352233326707 : Int) * (-352233326707 : Int) * (3410633041283320163034025 : Int) = (124068316443080199463849 : Int) * 1846789928845 * 1846789928845 := rfl
  have hBridge6 : (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogY) = N3.frac (124068316443080199463849) (3410633041283320163034025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082E2LogY ^ 2) = (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogY) := pow_two q11EdgeS001G010082E2LogY
  have hBridge8 : (q11EdgeS001G010082E2LogY ^ 2) = N3.frac (124068316443080199463849) (3410633041283320163034025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082E2LogH4 = N3.frac (38633578302104243588548916) (337652671087048696140368475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3410633041283320163034025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37516963454116521793374275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124068316443080199463849 : Int) * (1 : Int) * (37516963454116521793374275 : Int) = (124068316443080199463849 : Int) * 3410633041283320163034025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G010082E2LogY ^ 2) * q11EdgeS001G010082E2LogH5) = N3.frac (124068316443080199463849) (37516963454116521793374275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37516963454116521793374275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (337652671087048696140368475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37516963454116521793374275 + (124068316443080199463849 : Int) * 9) * (337652671087048696140368475 : Int) = (38633578302104243588548916 : Int) * 9 * 37516963454116521793374275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G010082E2LogY ^ 2) * q11EdgeS001G010082E2LogH5)) = N3.frac (38633578302104243588548916) (337652671087048696140368475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (337652671087048696140368475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (337652671087048696140368475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38633578302104243588548916 : Int) * 337652671087048696140368475 = (38633578302104243588548916 : Int) * 337652671087048696140368475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G010082E2LogY ^ 2) * q11EdgeS001G010082E2LogH5)) = q11EdgeS001G010082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082E2LogY ^ 2) 4 1 q11EdgeS001G010082E2LogH5 q11EdgeS001G010082E2LogH4 q11EdgeS001G010082E2LogH5_exact hBridge32
theorem q11EdgeS001G010082E2LogH3_exact : hsum (q11EdgeS001G010082E2LogY ^ 2) 3 3 = q11EdgeS001G010082E2LogH3 := by
  have hBridge1 : q11EdgeS001G010082E2LogY = N3.frac (-352233326707) (1846789928845) := rfl
  have hInt2 : (1846789928845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1846789928845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3410633041283320163034025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-352233326707 : Int) * (-352233326707 : Int) * (3410633041283320163034025 : Int) = (124068316443080199463849 : Int) * 1846789928845 * 1846789928845 := rfl
  have hBridge6 : (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogY) = N3.frac (124068316443080199463849) (3410633041283320163034025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082E2LogY ^ 2) = (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogY) := pow_two q11EdgeS001G010082E2LogY
  have hBridge8 : (q11EdgeS001G010082E2LogY ^ 2) = N3.frac (124068316443080199463849) (3410633041283320163034025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082E2LogH3 = N3.frac (1185161777613855384423652016113844519850971233325663) (8061265495409402360374965854640621818722662236533125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082E2LogH4 = N3.frac (38633578302104243588548916) (337652671087048696140368475) := rfl
  have hInt19 : (3410633041283320163034025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (337652671087048696140368475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1151609356487057480053566550662945974103237462361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124068316443080199463849 : Int) * (38633578302104243588548916 : Int) * (1151609356487057480053566550662945974103237462361875 : Int) = (4793203018113986338583637921556935106819110137684 : Int) * 3410633041283320163034025 * 337652671087048696140368475 := rfl
  have hBridge23 : ((q11EdgeS001G010082E2LogY ^ 2) * q11EdgeS001G010082E2LogH4) = N3.frac (4793203018113986338583637921556935106819110137684) (1151609356487057480053566550662945974103237462361875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1151609356487057480053566550662945974103237462361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8061265495409402360374965854640621818722662236533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1151609356487057480053566550662945974103237462361875 + (4793203018113986338583637921556935106819110137684 : Int) * 7) * (8061265495409402360374965854640621818722662236533125 : Int) = (1185161777613855384423652016113844519850971233325663 : Int) * 7 * 1151609356487057480053566550662945974103237462361875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G010082E2LogY ^ 2) * q11EdgeS001G010082E2LogH4)) = N3.frac (1185161777613855384423652016113844519850971233325663) (8061265495409402360374965854640621818722662236533125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8061265495409402360374965854640621818722662236533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8061265495409402360374965854640621818722662236533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1185161777613855384423652016113844519850971233325663 : Int) * 8061265495409402360374965854640621818722662236533125 = (1185161777613855384423652016113844519850971233325663 : Int) * 8061265495409402360374965854640621818722662236533125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G010082E2LogY ^ 2) * q11EdgeS001G010082E2LogH4)) = q11EdgeS001G010082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082E2LogY ^ 2) 3 2 q11EdgeS001G010082E2LogH4 q11EdgeS001G010082E2LogH3 q11EdgeS001G010082E2LogH4_exact hBridge32
theorem q11EdgeS001G010082E2LogH2_exact : hsum (q11EdgeS001G010082E2LogY ^ 2) 2 4 = q11EdgeS001G010082E2LogH2 := by
  have hBridge1 : q11EdgeS001G010082E2LogY = N3.frac (-352233326707) (1846789928845) := rfl
  have hInt2 : (1846789928845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1846789928845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3410633041283320163034025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-352233326707 : Int) * (-352233326707 : Int) * (3410633041283320163034025 : Int) = (124068316443080199463849 : Int) * 1846789928845 * 1846789928845 := rfl
  have hBridge6 : (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogY) = N3.frac (124068316443080199463849) (3410633041283320163034025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082E2LogY ^ 2) = (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogY) := pow_two q11EdgeS001G010082E2LogY
  have hBridge8 : (q11EdgeS001G010082E2LogY ^ 2) = N3.frac (124068316443080199463849) (3410633041283320163034025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082E2LogH2 = N3.frac (5645844717101331365990692006489198583297538118957944877089805971953295372512) (27494018453200460566778199880039432938088997732708841690013673112497414578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082E2LogH3 = N3.frac (1185161777613855384423652016113844519850971233325663) (8061265495409402360374965854640621818722662236533125) := rfl
  have hInt19 : (3410633041283320163034025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8061265495409402360374965854640621818722662236533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27494018453200460566778199880039432938088997732708841690013673112497414578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124068316443080199463849 : Int) * (1185161777613855384423652016113844519850971233325663 : Int) * (27494018453200460566778199880039432938088997732708841690013673112497414578125 : Int) = (147041026461239252635052030481311995679738572416176539087071349453812456887 : Int) * 3410633041283320163034025 * 8061265495409402360374965854640621818722662236533125 := rfl
  have hBridge23 : ((q11EdgeS001G010082E2LogY ^ 2) * q11EdgeS001G010082E2LogH3) = N3.frac (147041026461239252635052030481311995679738572416176539087071349453812456887) (27494018453200460566778199880039432938088997732708841690013673112497414578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27494018453200460566778199880039432938088997732708841690013673112497414578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27494018453200460566778199880039432938088997732708841690013673112497414578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27494018453200460566778199880039432938088997732708841690013673112497414578125 + (147041026461239252635052030481311995679738572416176539087071349453812456887 : Int) * 5) * (27494018453200460566778199880039432938088997732708841690013673112497414578125 : Int) = (5645844717101331365990692006489198583297538118957944877089805971953295372512 : Int) * 5 * 27494018453200460566778199880039432938088997732708841690013673112497414578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G010082E2LogY ^ 2) * q11EdgeS001G010082E2LogH3)) = N3.frac (5645844717101331365990692006489198583297538118957944877089805971953295372512) (27494018453200460566778199880039432938088997732708841690013673112497414578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27494018453200460566778199880039432938088997732708841690013673112497414578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27494018453200460566778199880039432938088997732708841690013673112497414578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5645844717101331365990692006489198583297538118957944877089805971953295372512 : Int) * 27494018453200460566778199880039432938088997732708841690013673112497414578125 = (5645844717101331365990692006489198583297538118957944877089805971953295372512 : Int) * 27494018453200460566778199880039432938088997732708841690013673112497414578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G010082E2LogY ^ 2) * q11EdgeS001G010082E2LogH3)) = q11EdgeS001G010082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082E2LogY ^ 2) 2 3 q11EdgeS001G010082E2LogH3 q11EdgeS001G010082E2LogH2 q11EdgeS001G010082E2LogH3_exact hBridge32
theorem q11EdgeS001G010082E2LogH1_exact : hsum (q11EdgeS001G010082E2LogY ^ 2) 1 5 = q11EdgeS001G010082E2LogH1 := by
  have hBridge1 : q11EdgeS001G010082E2LogY = N3.frac (-352233326707) (1846789928845) := rfl
  have hInt2 : (1846789928845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1846789928845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3410633041283320163034025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-352233326707 : Int) * (-352233326707 : Int) * (3410633041283320163034025 : Int) = (124068316443080199463849 : Int) * 1846789928845 * 1846789928845 := rfl
  have hBridge6 : (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogY) = N3.frac (124068316443080199463849) (3410633041283320163034025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082E2LogY ^ 2) = (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogY) := pow_two q11EdgeS001G010082E2LogY
  have hBridge8 : (q11EdgeS001G010082E2LogY ^ 2) = N3.frac (124068316443080199463849) (3410633041283320163034025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082E2LogH1 = N3.frac (31957806373662758186029141448807123708650345811892968552895007810842254086466640769478518783597553063) (93772007774138812796092561766689544007194023903116147352655090866268279864192400891130675765395703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082E2LogH2 = N3.frac (5645844717101331365990692006489198583297538118957944877089805971953295372512) (27494018453200460566778199880039432938088997732708841690013673112497414578125) := rfl
  have hInt19 : (3410633041283320163034025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27494018453200460566778199880039432938088997732708841690013673112497414578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93772007774138812796092561766689544007194023903116147352655090866268279864192400891130675765395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124068316443080199463849 : Int) * (5645844717101331365990692006489198583297538118957944877089805971953295372512 : Int) * (93772007774138812796092561766689544007194023903116147352655090866268279864192400891130675765395703125 : Int) = (700470448949820587331620859910609039585671177520919435343310855419494131735840472434960195132318688 : Int) * 3410633041283320163034025 * 27494018453200460566778199880039432938088997732708841690013673112497414578125 := rfl
  have hBridge23 : ((q11EdgeS001G010082E2LogY ^ 2) * q11EdgeS001G010082E2LogH2) = N3.frac (700470448949820587331620859910609039585671177520919435343310855419494131735840472434960195132318688) (93772007774138812796092561766689544007194023903116147352655090866268279864192400891130675765395703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93772007774138812796092561766689544007194023903116147352655090866268279864192400891130675765395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (93772007774138812796092561766689544007194023903116147352655090866268279864192400891130675765395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 93772007774138812796092561766689544007194023903116147352655090866268279864192400891130675765395703125 + (700470448949820587331620859910609039585671177520919435343310855419494131735840472434960195132318688 : Int) * 3) * (93772007774138812796092561766689544007194023903116147352655090866268279864192400891130675765395703125 : Int) = (31957806373662758186029141448807123708650345811892968552895007810842254086466640769478518783597553063 : Int) * 3 * 93772007774138812796092561766689544007194023903116147352655090866268279864192400891130675765395703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G010082E2LogY ^ 2) * q11EdgeS001G010082E2LogH2)) = N3.frac (31957806373662758186029141448807123708650345811892968552895007810842254086466640769478518783597553063) (93772007774138812796092561766689544007194023903116147352655090866268279864192400891130675765395703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93772007774138812796092561766689544007194023903116147352655090866268279864192400891130675765395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93772007774138812796092561766689544007194023903116147352655090866268279864192400891130675765395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31957806373662758186029141448807123708650345811892968552895007810842254086466640769478518783597553063 : Int) * 93772007774138812796092561766689544007194023903116147352655090866268279864192400891130675765395703125 = (31957806373662758186029141448807123708650345811892968552895007810842254086466640769478518783597553063 : Int) * 93772007774138812796092561766689544007194023903116147352655090866268279864192400891130675765395703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G010082E2LogY ^ 2) * q11EdgeS001G010082E2LogH2)) = q11EdgeS001G010082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082E2LogY ^ 2) 1 4 q11EdgeS001G010082E2LogH2 q11EdgeS001G010082E2LogH1 q11EdgeS001G010082E2LogH2_exact hBridge32
theorem q11EdgeS001G010082E2LogH0_exact : hsum (q11EdgeS001G010082E2LogY ^ 2) 0 6 = q11EdgeS001G010082E2LogH0 := by
  have hBridge1 : q11EdgeS001G010082E2LogY = N3.frac (-352233326707) (1846789928845) := rfl
  have hInt2 : (1846789928845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1846789928845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3410633041283320163034025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-352233326707 : Int) * (-352233326707 : Int) * (3410633041283320163034025 : Int) = (124068316443080199463849 : Int) * 1846789928845 * 1846789928845 := rfl
  have hBridge6 : (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogY) = N3.frac (124068316443080199463849) (3410633041283320163034025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082E2LogY ^ 2) = (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogY) := pow_two q11EdgeS001G010082E2LogY
  have hBridge8 : (q11EdgeS001G010082E2LogY ^ 2) = N3.frac (124068316443080199463849) (3410633041283320163034025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082E2LogH0 = N3.frac (323786859295948477155989165137386263230476541569370572930776419596057942079112996266723228858743021183415269851112239101547612) (319821908061954200773463755046335195448372578614337210781291671724541693415734624979985513720332184270024734736792198173828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082E2LogH1 = N3.frac (31957806373662758186029141448807123708650345811892968552895007810842254086466640769478518783597553063) (93772007774138812796092561766689544007194023903116147352655090866268279864192400891130675765395703125) := rfl
  have hInt19 : (3410633041283320163034025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93772007774138812796092561766689544007194023903116147352655090866268279864192400891130675765395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (319821908061954200773463755046335195448372578614337210781291671724541693415734624979985513720332184270024734736792198173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124068316443080199463849 : Int) * (31957806373662758186029141448807123708650345811892968552895007810842254086466640769478518783597553063 : Int) * (319821908061954200773463755046335195448372578614337210781291671724541693415734624979985513720332184270024734736792198173828125 : Int) = (3964951233994276382525410091051067782103962955033362149484747871516248663378371286737715138410836913390535114320040927719487 : Int) * 3410633041283320163034025 * 93772007774138812796092561766689544007194023903116147352655090866268279864192400891130675765395703125 := rfl
  have hBridge23 : ((q11EdgeS001G010082E2LogY ^ 2) * q11EdgeS001G010082E2LogH1) = N3.frac (3964951233994276382525410091051067782103962955033362149484747871516248663378371286737715138410836913390535114320040927719487) (319821908061954200773463755046335195448372578614337210781291671724541693415734624979985513720332184270024734736792198173828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (319821908061954200773463755046335195448372578614337210781291671724541693415734624979985513720332184270024734736792198173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (319821908061954200773463755046335195448372578614337210781291671724541693415734624979985513720332184270024734736792198173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 319821908061954200773463755046335195448372578614337210781291671724541693415734624979985513720332184270024734736792198173828125 + (3964951233994276382525410091051067782103962955033362149484747871516248663378371286737715138410836913390535114320040927719487 : Int) * 1) * (319821908061954200773463755046335195448372578614337210781291671724541693415734624979985513720332184270024734736792198173828125 : Int) = (323786859295948477155989165137386263230476541569370572930776419596057942079112996266723228858743021183415269851112239101547612 : Int) * 1 * 319821908061954200773463755046335195448372578614337210781291671724541693415734624979985513720332184270024734736792198173828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G010082E2LogY ^ 2) * q11EdgeS001G010082E2LogH1)) = N3.frac (323786859295948477155989165137386263230476541569370572930776419596057942079112996266723228858743021183415269851112239101547612) (319821908061954200773463755046335195448372578614337210781291671724541693415734624979985513720332184270024734736792198173828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (319821908061954200773463755046335195448372578614337210781291671724541693415734624979985513720332184270024734736792198173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (319821908061954200773463755046335195448372578614337210781291671724541693415734624979985513720332184270024734736792198173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (323786859295948477155989165137386263230476541569370572930776419596057942079112996266723228858743021183415269851112239101547612 : Int) * 319821908061954200773463755046335195448372578614337210781291671724541693415734624979985513720332184270024734736792198173828125 = (323786859295948477155989165137386263230476541569370572930776419596057942079112996266723228858743021183415269851112239101547612 : Int) * 319821908061954200773463755046335195448372578614337210781291671724541693415734624979985513720332184270024734736792198173828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G010082E2LogY ^ 2) * q11EdgeS001G010082E2LogH1)) = q11EdgeS001G010082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082E2LogY ^ 2) 0 5 q11EdgeS001G010082E2LogH1 q11EdgeS001G010082E2LogH0 q11EdgeS001G010082E2LogH1_exact hBridge32
theorem q11EdgeS001G010082E2LogP0_exact : (q11EdgeS001G010082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G010082E2LogP0 := by
  have hBridge1 : q11EdgeS001G010082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G010082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G010082E2LogP1_exact : (q11EdgeS001G010082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G010082E2LogP1 := by
  have hBridge1 : q11EdgeS001G010082E2LogP1 = N3.frac (124068316443080199463849) (3410633041283320163034025) := rfl
  have hBridge2 : q11EdgeS001G010082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G010082E2LogY = N3.frac (-352233326707) (1846789928845) := rfl
  have hInt4 : (1846789928845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1846789928845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3410633041283320163034025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-352233326707 : Int) * (-352233326707 : Int) * (3410633041283320163034025 : Int) = (124068316443080199463849 : Int) * 1846789928845 * 1846789928845 := rfl
  have hBridge8 : (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogY) = N3.frac (124068316443080199463849) (3410633041283320163034025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082E2LogY ^ 2) = (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogY) := pow_two q11EdgeS001G010082E2LogY
  have hBridge10 : (q11EdgeS001G010082E2LogY ^ 2) = N3.frac (124068316443080199463849) (3410633041283320163034025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3410633041283320163034025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3410633041283320163034025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (124068316443080199463849 : Int) * (3410633041283320163034025 : Int) = (124068316443080199463849 : Int) * 1 * 3410633041283320163034025 := rfl
  have hBridge15 : (q11EdgeS001G010082E2LogP0 * (q11EdgeS001G010082E2LogY ^ 2)) = N3.frac (124068316443080199463849) (3410633041283320163034025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3410633041283320163034025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3410633041283320163034025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (124068316443080199463849 : Int) * 3410633041283320163034025 = (124068316443080199463849 : Int) * 3410633041283320163034025 := rfl
  have hBridge19 : (q11EdgeS001G010082E2LogP0 * (q11EdgeS001G010082E2LogY ^ 2)) = q11EdgeS001G010082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082E2LogY ^ 2) 0 q11EdgeS001G010082E2LogP0 q11EdgeS001G010082E2LogP1 q11EdgeS001G010082E2LogP0_exact hBridge19
theorem q11EdgeS001G010082E2LogP2_exact : (q11EdgeS001G010082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G010082E2LogP2 := by
  have hBridge1 : q11EdgeS001G010082E2LogP2 = N3.frac (15392947145020284597167759773492215667057894801) (11632417742293509899530975259221676506093307700625) := rfl
  have hBridge2 : q11EdgeS001G010082E2LogP1 = N3.frac (124068316443080199463849) (3410633041283320163034025) := rfl
  have hBridge3 : q11EdgeS001G010082E2LogY = N3.frac (-352233326707) (1846789928845) := rfl
  have hInt4 : (1846789928845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1846789928845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3410633041283320163034025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-352233326707 : Int) * (-352233326707 : Int) * (3410633041283320163034025 : Int) = (124068316443080199463849 : Int) * 1846789928845 * 1846789928845 := rfl
  have hBridge8 : (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogY) = N3.frac (124068316443080199463849) (3410633041283320163034025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082E2LogY ^ 2) = (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogY) := pow_two q11EdgeS001G010082E2LogY
  have hBridge10 : (q11EdgeS001G010082E2LogY ^ 2) = N3.frac (124068316443080199463849) (3410633041283320163034025) := hBridge9.trans hBridge8
  have hInt11 : (3410633041283320163034025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3410633041283320163034025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11632417742293509899530975259221676506093307700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (124068316443080199463849 : Int) * (124068316443080199463849 : Int) * (11632417742293509899530975259221676506093307700625 : Int) = (15392947145020284597167759773492215667057894801 : Int) * 3410633041283320163034025 * 3410633041283320163034025 := rfl
  have hBridge15 : (q11EdgeS001G010082E2LogP1 * (q11EdgeS001G010082E2LogY ^ 2)) = N3.frac (15392947145020284597167759773492215667057894801) (11632417742293509899530975259221676506093307700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11632417742293509899530975259221676506093307700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11632417742293509899530975259221676506093307700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15392947145020284597167759773492215667057894801 : Int) * 11632417742293509899530975259221676506093307700625 = (15392947145020284597167759773492215667057894801 : Int) * 11632417742293509899530975259221676506093307700625 := rfl
  have hBridge19 : (q11EdgeS001G010082E2LogP1 * (q11EdgeS001G010082E2LogY ^ 2)) = q11EdgeS001G010082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082E2LogY ^ 2) 1 q11EdgeS001G010082E2LogP1 q11EdgeS001G010082E2LogP2 q11EdgeS001G010082E2LogP1_exact hBridge19
theorem q11EdgeS001G010082E2LogP3_exact : (q11EdgeS001G010082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G010082E2LogP3 := by
  have hBridge1 : q11EdgeS001G010082E2LogP3 = N3.frac (1909777037379984587163415023209960463855483728350745633897282844549049) (39673908301876566474427416854313756043418467146766005324695054996388765625) := rfl
  have hBridge2 : q11EdgeS001G010082E2LogP2 = N3.frac (15392947145020284597167759773492215667057894801) (11632417742293509899530975259221676506093307700625) := rfl
  have hBridge3 : q11EdgeS001G010082E2LogY = N3.frac (-352233326707) (1846789928845) := rfl
  have hInt4 : (1846789928845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1846789928845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3410633041283320163034025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-352233326707 : Int) * (-352233326707 : Int) * (3410633041283320163034025 : Int) = (124068316443080199463849 : Int) * 1846789928845 * 1846789928845 := rfl
  have hBridge8 : (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogY) = N3.frac (124068316443080199463849) (3410633041283320163034025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082E2LogY ^ 2) = (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogY) := pow_two q11EdgeS001G010082E2LogY
  have hBridge10 : (q11EdgeS001G010082E2LogY ^ 2) = N3.frac (124068316443080199463849) (3410633041283320163034025) := hBridge9.trans hBridge8
  have hInt11 : (11632417742293509899530975259221676506093307700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3410633041283320163034025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39673908301876566474427416854313756043418467146766005324695054996388765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15392947145020284597167759773492215667057894801 : Int) * (124068316443080199463849 : Int) * (39673908301876566474427416854313756043418467146766005324695054996388765625 : Int) = (1909777037379984587163415023209960463855483728350745633897282844549049 : Int) * 11632417742293509899530975259221676506093307700625 * 3410633041283320163034025 := rfl
  have hBridge15 : (q11EdgeS001G010082E2LogP2 * (q11EdgeS001G010082E2LogY ^ 2)) = N3.frac (1909777037379984587163415023209960463855483728350745633897282844549049) (39673908301876566474427416854313756043418467146766005324695054996388765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39673908301876566474427416854313756043418467146766005324695054996388765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39673908301876566474427416854313756043418467146766005324695054996388765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1909777037379984587163415023209960463855483728350745633897282844549049 : Int) * 39673908301876566474427416854313756043418467146766005324695054996388765625 = (1909777037379984587163415023209960463855483728350745633897282844549049 : Int) * 39673908301876566474427416854313756043418467146766005324695054996388765625 := rfl
  have hBridge19 : (q11EdgeS001G010082E2LogP2 * (q11EdgeS001G010082E2LogY ^ 2)) = q11EdgeS001G010082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082E2LogY ^ 2) 2 q11EdgeS001G010082E2LogP2 q11EdgeS001G010082E2LogP3 q11EdgeS001G010082E2LogP2_exact hBridge19
theorem q11EdgeS001G010082E2LogP4_exact : (q11EdgeS001G010082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G010082E2LogP4 := by
  have hBridge1 : q11EdgeS001G010082E2LogP4 = N3.frac (236942821809388130489122297247727953951750529750015456939800988676244528691183446341982829601) (135313142531224838089599656228989240991621968114164714794596090716115843959873594359495924625390625) := rfl
  have hBridge2 : q11EdgeS001G010082E2LogP3 = N3.frac (1909777037379984587163415023209960463855483728350745633897282844549049) (39673908301876566474427416854313756043418467146766005324695054996388765625) := rfl
  have hBridge3 : q11EdgeS001G010082E2LogY = N3.frac (-352233326707) (1846789928845) := rfl
  have hInt4 : (1846789928845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1846789928845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3410633041283320163034025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-352233326707 : Int) * (-352233326707 : Int) * (3410633041283320163034025 : Int) = (124068316443080199463849 : Int) * 1846789928845 * 1846789928845 := rfl
  have hBridge8 : (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogY) = N3.frac (124068316443080199463849) (3410633041283320163034025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082E2LogY ^ 2) = (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogY) := pow_two q11EdgeS001G010082E2LogY
  have hBridge10 : (q11EdgeS001G010082E2LogY ^ 2) = N3.frac (124068316443080199463849) (3410633041283320163034025) := hBridge9.trans hBridge8
  have hInt11 : (39673908301876566474427416854313756043418467146766005324695054996388765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3410633041283320163034025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (135313142531224838089599656228989240991621968114164714794596090716115843959873594359495924625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1909777037379984587163415023209960463855483728350745633897282844549049 : Int) * (124068316443080199463849 : Int) * (135313142531224838089599656228989240991621968114164714794596090716115843959873594359495924625390625 : Int) = (236942821809388130489122297247727953951750529750015456939800988676244528691183446341982829601 : Int) * 39673908301876566474427416854313756043418467146766005324695054996388765625 * 3410633041283320163034025 := rfl
  have hBridge15 : (q11EdgeS001G010082E2LogP3 * (q11EdgeS001G010082E2LogY ^ 2)) = N3.frac (236942821809388130489122297247727953951750529750015456939800988676244528691183446341982829601) (135313142531224838089599656228989240991621968114164714794596090716115843959873594359495924625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (135313142531224838089599656228989240991621968114164714794596090716115843959873594359495924625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (135313142531224838089599656228989240991621968114164714794596090716115843959873594359495924625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (236942821809388130489122297247727953951750529750015456939800988676244528691183446341982829601 : Int) * 135313142531224838089599656228989240991621968114164714794596090716115843959873594359495924625390625 = (236942821809388130489122297247727953951750529750015456939800988676244528691183446341982829601 : Int) * 135313142531224838089599656228989240991621968114164714794596090716115843959873594359495924625390625 := rfl
  have hBridge19 : (q11EdgeS001G010082E2LogP3 * (q11EdgeS001G010082E2LogY ^ 2)) = q11EdgeS001G010082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082E2LogY ^ 2) 3 q11EdgeS001G010082E2LogP3 q11EdgeS001G010082E2LogP4 q11EdgeS001G010082E2LogP3_exact hBridge19
theorem q11EdgeS001G010082E2LogP5_exact : (q11EdgeS001G010082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G010082E2LogP5 := by
  have hBridge1 : q11EdgeS001G010082E2LogP5 = N3.frac (29397096995163531089004583616398191812028576069058143549049422428174600648065735376364289109099346512476564126594249) (461503474836874748590856789388651075683077314017802612960016842315355978954884018730137826436265778167423859649050791015625) := rfl
  have hBridge2 : q11EdgeS001G010082E2LogP4 = N3.frac (236942821809388130489122297247727953951750529750015456939800988676244528691183446341982829601) (135313142531224838089599656228989240991621968114164714794596090716115843959873594359495924625390625) := rfl
  have hBridge3 : q11EdgeS001G010082E2LogY = N3.frac (-352233326707) (1846789928845) := rfl
  have hInt4 : (1846789928845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1846789928845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3410633041283320163034025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-352233326707 : Int) * (-352233326707 : Int) * (3410633041283320163034025 : Int) = (124068316443080199463849 : Int) * 1846789928845 * 1846789928845 := rfl
  have hBridge8 : (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogY) = N3.frac (124068316443080199463849) (3410633041283320163034025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082E2LogY ^ 2) = (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogY) := pow_two q11EdgeS001G010082E2LogY
  have hBridge10 : (q11EdgeS001G010082E2LogY ^ 2) = N3.frac (124068316443080199463849) (3410633041283320163034025) := hBridge9.trans hBridge8
  have hInt11 : (135313142531224838089599656228989240991621968114164714794596090716115843959873594359495924625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3410633041283320163034025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (461503474836874748590856789388651075683077314017802612960016842315355978954884018730137826436265778167423859649050791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (236942821809388130489122297247727953951750529750015456939800988676244528691183446341982829601 : Int) * (124068316443080199463849 : Int) * (461503474836874748590856789388651075683077314017802612960016842315355978954884018730137826436265778167423859649050791015625 : Int) = (29397096995163531089004583616398191812028576069058143549049422428174600648065735376364289109099346512476564126594249 : Int) * 135313142531224838089599656228989240991621968114164714794596090716115843959873594359495924625390625 * 3410633041283320163034025 := rfl
  have hBridge15 : (q11EdgeS001G010082E2LogP4 * (q11EdgeS001G010082E2LogY ^ 2)) = N3.frac (29397096995163531089004583616398191812028576069058143549049422428174600648065735376364289109099346512476564126594249) (461503474836874748590856789388651075683077314017802612960016842315355978954884018730137826436265778167423859649050791015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (461503474836874748590856789388651075683077314017802612960016842315355978954884018730137826436265778167423859649050791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (461503474836874748590856789388651075683077314017802612960016842315355978954884018730137826436265778167423859649050791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29397096995163531089004583616398191812028576069058143549049422428174600648065735376364289109099346512476564126594249 : Int) * 461503474836874748590856789388651075683077314017802612960016842315355978954884018730137826436265778167423859649050791015625 = (29397096995163531089004583616398191812028576069058143549049422428174600648065735376364289109099346512476564126594249 : Int) * 461503474836874748590856789388651075683077314017802612960016842315355978954884018730137826436265778167423859649050791015625 := rfl
  have hBridge19 : (q11EdgeS001G010082E2LogP4 * (q11EdgeS001G010082E2LogY ^ 2)) = q11EdgeS001G010082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082E2LogY ^ 2) 4 q11EdgeS001G010082E2LogP4 q11EdgeS001G010082E2LogP5 q11EdgeS001G010082E2LogP4_exact hBridge19
theorem q11EdgeS001G010082E2LogP6_exact : (q11EdgeS001G010082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G010082E2LogP6 := by
  have hBridge1 : q11EdgeS001G010082E2LogP6 = N3.frac (3647248332503871047101618242136159996332911573962420528399388208776188833771715251223998883948568602047910603137254085228066832732166804401) (1574018999945710342454096764300781778344948327118253707776810981132353661653924609024173230344108974411073714497009604433081361996009763711181640625) := rfl
  have hBridge2 : q11EdgeS001G010082E2LogP5 = N3.frac (29397096995163531089004583616398191812028576069058143549049422428174600648065735376364289109099346512476564126594249) (461503474836874748590856789388651075683077314017802612960016842315355978954884018730137826436265778167423859649050791015625) := rfl
  have hBridge3 : q11EdgeS001G010082E2LogY = N3.frac (-352233326707) (1846789928845) := rfl
  have hInt4 : (1846789928845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1846789928845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3410633041283320163034025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-352233326707 : Int) * (-352233326707 : Int) * (3410633041283320163034025 : Int) = (124068316443080199463849 : Int) * 1846789928845 * 1846789928845 := rfl
  have hBridge8 : (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogY) = N3.frac (124068316443080199463849) (3410633041283320163034025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082E2LogY ^ 2) = (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogY) := pow_two q11EdgeS001G010082E2LogY
  have hBridge10 : (q11EdgeS001G010082E2LogY ^ 2) = N3.frac (124068316443080199463849) (3410633041283320163034025) := hBridge9.trans hBridge8
  have hInt11 : (461503474836874748590856789388651075683077314017802612960016842315355978954884018730137826436265778167423859649050791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3410633041283320163034025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1574018999945710342454096764300781778344948327118253707776810981132353661653924609024173230344108974411073714497009604433081361996009763711181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29397096995163531089004583616398191812028576069058143549049422428174600648065735376364289109099346512476564126594249 : Int) * (124068316443080199463849 : Int) * (1574018999945710342454096764300781778344948327118253707776810981132353661653924609024173230344108974411073714497009604433081361996009763711181640625 : Int) = (3647248332503871047101618242136159996332911573962420528399388208776188833771715251223998883948568602047910603137254085228066832732166804401 : Int) * 461503474836874748590856789388651075683077314017802612960016842315355978954884018730137826436265778167423859649050791015625 * 3410633041283320163034025 := rfl
  have hBridge15 : (q11EdgeS001G010082E2LogP5 * (q11EdgeS001G010082E2LogY ^ 2)) = N3.frac (3647248332503871047101618242136159996332911573962420528399388208776188833771715251223998883948568602047910603137254085228066832732166804401) (1574018999945710342454096764300781778344948327118253707776810981132353661653924609024173230344108974411073714497009604433081361996009763711181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1574018999945710342454096764300781778344948327118253707776810981132353661653924609024173230344108974411073714497009604433081361996009763711181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1574018999945710342454096764300781778344948327118253707776810981132353661653924609024173230344108974411073714497009604433081361996009763711181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3647248332503871047101618242136159996332911573962420528399388208776188833771715251223998883948568602047910603137254085228066832732166804401 : Int) * 1574018999945710342454096764300781778344948327118253707776810981132353661653924609024173230344108974411073714497009604433081361996009763711181640625 = (3647248332503871047101618242136159996332911573962420528399388208776188833771715251223998883948568602047910603137254085228066832732166804401 : Int) * 1574018999945710342454096764300781778344948327118253707776810981132353661653924609024173230344108974411073714497009604433081361996009763711181640625 := rfl
  have hBridge19 : (q11EdgeS001G010082E2LogP5 * (q11EdgeS001G010082E2LogY ^ 2)) = q11EdgeS001G010082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082E2LogY ^ 2) 5 q11EdgeS001G010082E2LogP5 q11EdgeS001G010082E2LogP6 q11EdgeS001G010082E2LogP5_exact hBridge19
def q11EdgeS001G010082E2LogPositive : QI := ⟨((-1948860251619 : Rat) / 1099511627776), ((-1948860249599 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G010082E2LogPositive_exact : logPos q11EdgeS001G010082E2LogArgument q11EdgeS001G010082E2LogK = q11EdgeS001G010082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G010082E2LogArgument q11EdgeS001G010082E2LogK q11EdgeS001G010082E2LogDown q11EdgeS001G010082E2LogUp q11EdgeS001G010082E2LogY q11EdgeS001G010082E2LogH0 q11EdgeS001G010082E2LogP6 q11EdgeS001G010082E2LogPositive
    q11EdgeS001G010082E2LogDown_exact q11EdgeS001G010082E2LogUp_exact q11EdgeS001G010082E2LogY_exact q11EdgeS001G010082E2LogH0_exact q11EdgeS001G010082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082E2LogDown = N3.frac (747278301069) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G010082E2LogUp = N3.frac (373639150535) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G010082E2LogY = N3.frac (-352233326707) (1846789928845) := rfl
  have hBridge7 : q11EdgeS001G010082E2LogH0 = N3.frac (323786859295948477155989165137386263230476541569370572930776419596057942079112996266723228858743021183415269851112239101547612) (319821908061954200773463755046335195448372578614337210781291671724541693415734624979985513720332184270024734736792198173828125) := rfl
  have hBridge8 : q11EdgeS001G010082E2LogP6 = N3.frac (3647248332503871047101618242136159996332911573962420528399388208776188833771715251223998883948568602047910603137254085228066832732166804401) (1574018999945710342454096764300781778344948327118253707776810981132353661653924609024173230344108974411073714497009604433081361996009763711181640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (747278301069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 747278301068 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G010082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1846789928845 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1846789928844 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-352233326707 : Int) * 1 < (0 : Int) * 1846789928845 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 352233326706 rfl
  have hBridge16 : q11EdgeS001G010082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G010082E2LogY) = N3.frac (352233326707) (1846789928845) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-352233326707) (1846789928845))
  have hInt18 : (1846789928845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (319821908061954200773463755046335195448372578614337210781291671724541693415734624979985513720332184270024734736792198173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (590643878832808530298073972146207885280119162330220986195617413281357452423480353070190206432703045817802408130950463468995181910009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-352233326707 : Int) * (323786859295948477155989165137386263230476541569370572930776419596057942079112996266723228858743021183415269851112239101547612 : Int) * (590643878832808530298073972146207885280119162330220986195617413281357452423480353070190206432703045817802408130950463468995181910009765625 : Int) = (-114048522593823259955524657805589150196514344905903571519477941098749994081654290854786394382947561333854132515519384562781720166911673684 : Int) * 1846789928845 * 319821908061954200773463755046335195448372578614337210781291671724541693415734624979985513720332184270024734736792198173828125 := rfl
  have hBridge22 : (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogH0) = N3.frac (-114048522593823259955524657805589150196514344905903571519477941098749994081654290854786394382947561333854132515519384562781720166911673684) (590643878832808530298073972146207885280119162330220986195617413281357452423480353070190206432703045817802408130950463468995181910009765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (590643878832808530298073972146207885280119162330220986195617413281357452423480353070190206432703045817802408130950463468995181910009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (590643878832808530298073972146207885280119162330220986195617413281357452423480353070190206432703045817802408130950463468995181910009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-114048522593823259955524657805589150196514344905903571519477941098749994081654290854786394382947561333854132515519384562781720166911673684 : Int) * (590643878832808530298073972146207885280119162330220986195617413281357452423480353070190206432703045817802408130950463468995181910009765625 : Int) = (-228097045187646519911049315611178300393028689811807143038955882197499988163308581709572788765895122667708265031038769125563440333823347368 : Int) * 1 * 590643878832808530298073972146207885280119162330220986195617413281357452423480353070190206432703045817802408130950463468995181910009765625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogH0)) = N3.frac (-228097045187646519911049315611178300393028689811807143038955882197499988163308581709572788765895122667708265031038769125563440333823347368) (590643878832808530298073972146207885280119162330220986195617413281357452423480353070190206432703045817802408130950463468995181910009765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1846789928845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1574018999945710342454096764300781778344948327118253707776810981132353661653924609024173230344108974411073714497009604433081361996009763711181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2906882436910416462203781946021785516607539682903921548885794174986434056333226633714747324952150807717552750975982212336251925084706558698098405220714111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (352233326707 : Int) * (3647248332503871047101618242136159996332911573962420528399388208776188833771715251223998883948568602047910603137254085228066832732166804401 : Int) * (2906882436910416462203781946021785516607539682903921548885794174986434056333226633714747324952150807717552750975982212336251925084706558698098405220714111328125 : Int) = (1284682413484396977875942483710737077566754364368046864520225278720786846128237893140157380528859542590143964741573837365008087299780031442597598437507 : Int) * 1846789928845 * 1574018999945710342454096764300781778344948327118253707776810981132353661653924609024173230344108974411073714497009604433081361996009763711181640625 := rfl
  have hBridge32 : ((-q11EdgeS001G010082E2LogY) * q11EdgeS001G010082E2LogP6) = N3.frac (1284682413484396977875942483710737077566754364368046864520225278720786846128237893140157380528859542590143964741573837365008087299780031442597598437507) (2906882436910416462203781946021785516607539682903921548885794174986434056333226633714747324952150807717552750975982212336251925084706558698098405220714111328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1846789928845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1846789928845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3410633041283320163034025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-352233326707 : Int) * (-352233326707 : Int) * (3410633041283320163034025 : Int) = (124068316443080199463849 : Int) * 1846789928845 * 1846789928845 := rfl
  have hBridge37 : (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogY) = N3.frac (124068316443080199463849) (3410633041283320163034025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G010082E2LogY ^ 2) = (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogY) := pow_two q11EdgeS001G010082E2LogY
  have hBridge39 : (q11EdgeS001G010082E2LogY ^ 2) = N3.frac (124068316443080199463849) (3410633041283320163034025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3410633041283320163034025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3410633041283320163034025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3410633041283320163034025 - (124068316443080199463849 : Int) * 1) * (3410633041283320163034025 : Int) = (3286564724840239963570176 : Int) * 1 * 3410633041283320163034025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G010082E2LogY ^ 2)) = N3.frac (3286564724840239963570176) (3410633041283320163034025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2906882436910416462203781946021785516607539682903921548885794174986434056333226633714747324952150807717552750975982212336251925084706558698098405220714111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3410633041283320163034025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2801139014595557576850449652149204756177353342989099176254574679097061554245706618119398105945070129293319864525747558196424610432749225040080063692800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3286564724840239963570176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1284682413484396977875942483710737077566754364368046864520225278720786846128237893140157380528859542590143964741573837365008087299780031442597598437507 : Int) * 3410633041283320163034025 * (2801139014595557576850449652149204756177353342989099176254574679097061554245706618119398105945070129293319864525747558196424610432749225040080063692800000000000 : Int) = (1284682413484396977875942483710737077566754364368046864520225278720786846128237893140157380528859542590143964741573837365008087299780031442597598437507 : Int) * 2906882436910416462203781946021785516607539682903921548885794174986434056333226633714747324952150807717552750975982212336251925084706558698098405220714111328125 * (3286564724840239963570176 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G010082E2LogY) * q11EdgeS001G010082E2LogP6) / ((1 : Rat) - (q11EdgeS001G010082E2LogY ^ 2))) = N3.frac (1284682413484396977875942483710737077566754364368046864520225278720786846128237893140157380528859542590143964741573837365008087299780031442597598437507) (2801139014595557576850449652149204756177353342989099176254574679097061554245706618119398105945070129293319864525747558196424610432749225040080063692800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2801139014595557576850449652149204756177353342989099176254574679097061554245706618119398105945070129293319864525747558196424610432749225040080063692800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1400569507297778788425224826074602378088676671494549588127287339548530777122853309059699052972535064646659932262873779098212305216374612520040031846400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1284682413484396977875942483710737077566754364368046864520225278720786846128237893140157380528859542590143964741573837365008087299780031442597598437507 : Int) * (1400569507297778788425224826074602378088676671494549588127287339548530777122853309059699052972535064646659932262873779098212305216374612520040031846400000000000 : Int) = (1284682413484396977875942483710737077566754364368046864520225278720786846128237893140157380528859542590143964741573837365008087299780031442597598437507 : Int) * 1 * 2801139014595557576850449652149204756177353342989099176254574679097061554245706618119398105945070129293319864525747558196424610432749225040080063692800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G010082E2LogY) * q11EdgeS001G010082E2LogP6) / ((1 : Rat) - (q11EdgeS001G010082E2LogY ^ 2)))) = N3.frac (1284682413484396977875942483710737077566754364368046864520225278720786846128237893140157380528859542590143964741573837365008087299780031442597598437507) (1400569507297778788425224826074602378088676671494549588127287339548530777122853309059699052972535064646659932262873779098212305216374612520040031846400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G010082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G010082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G010082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G010082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((373639150535 : Int) * 1099511627776 - (747278301069 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G010082E2LogUp - q11EdgeS001G010082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (747278301069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (747278301069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (747278301069 : Int) = (1 : Int) * 1099511627776 * (747278301069 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G010082E2LogUp - q11EdgeS001G010082E2LogDown) / q11EdgeS001G010082E2LogDown) = N3.frac (1) (747278301069) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (590643878832808530298073972146207885280119162330220986195617413281357452423480353070190206432703045817802408130950463468995181910009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1400569507297778788425224826074602378088676671494549588127287339548530777122853309059699052972535064646659932262873779098212305216374612520040031846400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2396530045820643704638718035727652958062846749001784850795580558783041551965771217724373935086337777284284772983139577568052166703574336978735165603840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-228097045187646519911049315611178300393028689811807143038955882197499988163308581709572788765895122667708265031038769125563440333823347368 : Int) * 1400569507297778788425224826074602378088676671494549588127287339548530777122853309059699052972535064646659932262873779098212305216374612520040031846400000000000 - (1284682413484396977875942483710737077566754364368046864520225278720786846128237893140157380528859542590143964741573837365008087299780031442597598437507 : Int) * 590643878832808530298073972146207885280119162330220986195617413281357452423480353070190206432703045817802408130950463468995181910009765625) * (2396530045820643704638718035727652958062846749001784850795580558783041551965771217724373935086337777284284772983139577568052166703574336978735165603840000000000 : Int) = (-925500869548863075246080753866849094995307714875932857293178211753037340741478472026631919092332203110669125609596284176464080440852265666597366923756542873187 : Int) * 590643878832808530298073972146207885280119162330220986195617413281357452423480353070190206432703045817802408130950463468995181910009765625 * 1400569507297778788425224826074602378088676671494549588127287339548530777122853309059699052972535064646659932262873779098212305216374612520040031846400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082E2LogY) * q11EdgeS001G010082E2LogP6) / ((1 : Rat) - (q11EdgeS001G010082E2LogY ^ 2))))) = N3.frac (-925500869548863075246080753866849094995307714875932857293178211753037340741478472026631919092332203110669125609596284176464080440852265666597366923756542873187) (2396530045820643704638718035727652958062846749001784850795580558783041551965771217724373935086337777284284772983139577568052166703574336978735165603840000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G010082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2396530045820643704638718035727652958062846749001784850795580558783041551965771217724373935086337777284284772983139577568052166703574336978735165603840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (117018068643586118390562404088264304592912438916102775917752956971828200779578672740447946049137586781459217430817362185940047202322965672789803008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-925500869548863075246080753866849094995307714875932857293178211753037340741478472026631919092332203110669125609596284176464080440852265666597366923756542873187 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 2396530045820643704638718035727652958062846749001784850795580558783041551965771217724373935086337777284284772983139577568052166703574336978735165603840000000000) * (117018068643586118390562404088264304592912438916102775917752956971828200779578672740447946049137586781459217430817362185940047202322965672789803008000000000000000000000 : Int) = (-207411960855684303253388160072172579669526577994350108759959602302031686854819585102612935602581777082974439918057884451444202668195640904968450456360842402159488243063 : Int) * 2396530045820643704638718035727652958062846749001784850795580558783041551965771217724373935086337777284284772983139577568052166703574336978735165603840000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082E2LogY) * q11EdgeS001G010082E2LogP6) / ((1 : Rat) - (q11EdgeS001G010082E2LogY ^ 2))))) + ((q11EdgeS001G010082E2LogK : Rat) * L2.hi)) = N3.frac (-207411960855684303253388160072172579669526577994350108759959602302031686854819585102612935602581777082974439918057884451444202668195640904968450456360842402159488243063) (117018068643586118390562404088264304592912438916102775917752956971828200779578672740447946049137586781459217430817362185940047202322965672789803008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (590643878832808530298073972146207885280119162330220986195617413281357452423480353070190206432703045817802408130950463468995181910009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1400569507297778788425224826074602378088676671494549588127287339548530777122853309059699052972535064646659932262873779098212305216374612520040031846400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (107843852061928966708742311607744383112828103705080318285801125145236869838459704797596827078885199977792814784241280990562347501660845164043082452172800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-228097045187646519911049315611178300393028689811807143038955882197499988163308581709572788765895122667708265031038769125563440333823347368 : Int) * 1400569507297778788425224826074602378088676671494549588127287339548530777122853309059699052972535064646659932262873779098212305216374612520040031846400000000000 + (1284682413484396977875942483710737077566754364368046864520225278720786846128237893140157380528859542590143964741573837365008087299780031442597598437507 : Int) * 590643878832808530298073972146207885280119162330220986195617413281357452423480353070190206432703045817802408130950463468995181910009765625) * (107843852061928966708742311607744383112828103705080318285801125145236869838459704797596827078885199977792814784241280990562347501660845164043082452172800000000000 : Int) = (-41647538931857746709476499331113066783335337224136806465513802392771987410365356937449800815570712538535741093549662217738512665627106510830756669409014269917337 : Int) * 590643878832808530298073972146207885280119162330220986195617413281357452423480353070190206432703045817802408130950463468995181910009765625 * 1400569507297778788425224826074602378088676671494549588127287339548530777122853309059699052972535064646659932262873779098212305216374612520040031846400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082E2LogY) * q11EdgeS001G010082E2LogP6) / ((1 : Rat) - (q11EdgeS001G010082E2LogY ^ 2))))) = N3.frac (-41647538931857746709476499331113066783335337224136806465513802392771987410365356937449800815570712538535741093549662217738512665627106510830756669409014269917337) (107843852061928966708742311607744383112828103705080318285801125145236869838459704797596827078885199977792814784241280990562347501660845164043082452172800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (107843852061928966708742311607744383112828103705080318285801125145236869838459704797596827078885199977792814784241280990562347501660845164043082452172800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (747278301069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (107843852061928966708742311607744383112828103705080318285801125145236869838459704797596827078885199977792814784241280990562347501660845164043082452172800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-41647538931857746709476499331113066783335337224136806465513802392771987410365356937449800815570712538535741093549662217738512665627106510830756669409014269917337 : Int) * 747278301069 + (1 : Int) * 107843852061928966708742311607744383112828103705080318285801125145236869838459704797596827078885199977792814784241280990562347501660845164043082452172800000000000) * (107843852061928966708742311607744383112828103705080318285801125145236869838459704797596827078885199977792814784241280990562347501660845164043082452172800000000000 : Int) = (-41647538931713431195553967815979339332759307198312355245534924424378712004224397858785567624662410308967573361970381098875580656326036173904317543597814269917337 : Int) * 107843852061928966708742311607744383112828103705080318285801125145236869838459704797596827078885199977792814784241280990562347501660845164043082452172800000000000 * 747278301069 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082E2LogY) * q11EdgeS001G010082E2LogP6) / ((1 : Rat) - (q11EdgeS001G010082E2LogY ^ 2))))) + ((q11EdgeS001G010082E2LogUp - q11EdgeS001G010082E2LogDown) / q11EdgeS001G010082E2LogDown)) = N3.frac (-41647538931713431195553967815979339332759307198312355245534924424378712004224397858785567624662410308967573361970381098875580656326036173904317543597814269917337) (107843852061928966708742311607744383112828103705080318285801125145236869838459704797596827078885199977792814784241280990562347501660845164043082452172800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G010082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (107843852061928966708742311607744383112828103705080318285801125145236869838459704797596827078885199977792814784241280990562347501660845164043082452172800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1053162617792275065515061636794378741336211950244924983259776612746453807016208054664031514442238281033132956877356259673460424820906691055108227072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-41647538931713431195553967815979339332759307198312355245534924424378712004224397858785567624662410308967573361970381098875580656326036173904317543597814269917337 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 107843852061928966708742311607744383112828103705080318285801125145236869838459704797596827078885199977792814784241280990562347501660845164043082452172800000000000) * (1053162617792275065515061636794378741336211950244924983259776612746453807016208054664031514442238281033132956877356259673460424820906691055108227072000000000000000000000 : Int) = (-1866707645767707487183468501077749233867076852395243634123974786812834703512578066385397841573924878115835086756473869349903208846956096825637063257886723712168166014673 : Int) * 107843852061928966708742311607744383112828103705080318285801125145236869838459704797596827078885199977792814784241280990562347501660845164043082452172800000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082E2LogY) * q11EdgeS001G010082E2LogP6) / ((1 : Rat) - (q11EdgeS001G010082E2LogY ^ 2))))) + ((q11EdgeS001G010082E2LogUp - q11EdgeS001G010082E2LogDown) / q11EdgeS001G010082E2LogDown)) + ((q11EdgeS001G010082E2LogK : Rat) * L2.lo)) = N3.frac (-1866707645767707487183468501077749233867076852395243634123974786812834703512578066385397841573924878115835086756473869349903208846956096825637063257886723712168166014673) (1053162617792275065515061636794378741336211950244924983259776612746453807016208054664031514442238281033132956877356259673460424820906691055108227072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (117018068643586118390562404088264304592912438916102775917752956971828200779578672740447946049137586781459217430817362185940047202322965672789803008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1948860251619 : Int) * 117018068643586118390562404088264304592912438916102775917752956971828200779578672740447946049137586781459217430817362185940047202322965672789803008000000000000000000000 ≤ (-207411960855684303253388160072172579669526577994350108759959602302031686854819585102612935602581777082974439918057884451444202668195640904968450456360842402159488243063 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63214624621741678256204220685181156208114092030582194089930860055960306776531600825461164209059396103818604726640145021640326126004424670603187127019064306666529882112 rfl
  have hInt115 : (-207411960855684303253388160072172579669526577994350108759959602302031686854819585102612935602581777082974439918057884451444202668195640904968450456360842402159488243063 : Int) * 1099511627776 < ((-1948860251619 : Int)+1) * 117018068643586118390562404088264304592912438916102775917752956971828200779578672740447946049137586781459217430817362185940047202322965672789803008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53803444021844440134358183403083148384798346885520581827822096915867894003047071914986781840078190677640612704177217164299721076318541002186615880980935693333470117887 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082E2LogY) * q11EdgeS001G010082E2LogP6) / ((1 : Rat) - (q11EdgeS001G010082E2LogY ^ 2))))) + ((q11EdgeS001G010082E2LogK : Rat) * L2.hi))) = N3.frac (-1948860251619) 1099511627776 := root129_rdn_cert (-1948860251619 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1053162617792275065515061636794378741336211950244924983259776612746453807016208054664031514442238281033132956877356259673460424820906691055108227072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1948860249599 : Int)-1) * 1053162617792275065515061636794378741336211950244924983259776612746453807016208054664031514442238281033132956877356259673460424820906691055108227072000000000000000000000 < (-1866707645767707487183468501077749233867076852395243634123974786812834703512578066385397841573924878115835086756473869349903208846956096825637063257886723712168166014673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85728722621264864858627253897281680842471333170773521534043948540405996391532031863392582622204088805792620421265944831867144404632895676083912614402486958287069642751 rfl
  have hInt119 : (-1866707645767707487183468501077749233867076852395243634123974786812834703512578066385397841573924878115835086756473869349903208846956096825637063257886723712168166014673 : Int) * 1099511627776 ≤ (-1948860249599 : Int) * 1053162617792275065515061636794378741336211950244924983259776612746453807016208054664031514442238281033132956877356259673460424820906691055108227072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 967433895171010200656434382897097060493740617074151461725732664206047810624676022800638931820034192227340336456090314841593280416273795379024314457597513041712930357248 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082E2LogY) * q11EdgeS001G010082E2LogP6) / ((1 : Rat) - (q11EdgeS001G010082E2LogY ^ 2))))) + ((q11EdgeS001G010082E2LogUp - q11EdgeS001G010082E2LogDown) / q11EdgeS001G010082E2LogDown)) + ((q11EdgeS001G010082E2LogK : Rat) * L2.lo))) = N3.frac (-1948860249599) 1099511627776 := root129_rup_cert (-1948860249599 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G010082E2LogPositive.lo = N3.frac (-1948860251619) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G010082E2LogPositive.hi = N3.frac (-1948860249599) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1948860251619 : Int) * 1099511627776 = (-1948860251619 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082E2LogY) * q11EdgeS001G010082E2LogP6) / ((1 : Rat) - (q11EdgeS001G010082E2LogY ^ 2))))) + ((q11EdgeS001G010082E2LogK : Rat) * L2.hi))) = q11EdgeS001G010082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1948860249599 : Int) * 1099511627776 = (-1948860249599 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G010082E2LogY * q11EdgeS001G010082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082E2LogY) * q11EdgeS001G010082E2LogP6) / ((1 : Rat) - (q11EdgeS001G010082E2LogY ^ 2))))) + ((q11EdgeS001G010082E2LogUp - q11EdgeS001G010082E2LogDown) / q11EdgeS001G010082E2LogDown)) + ((q11EdgeS001G010082E2LogK : Rat) * L2.lo))) = q11EdgeS001G010082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G010082E2LogValue : QI := ⟨((-1948860251619 : Rat) / 1099511627776), ((-1948860249599 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G010082E2LogValue_exact : logI q11EdgeS001G010082E2LogArgument = q11EdgeS001G010082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G010082E2LogArgument q11EdgeS001G010082E2LogK q11EdgeS001G010082E2LogPositive q11EdgeS001G010082E2LogValue q11EdgeS001G010082E2LogK_exact q11EdgeS001G010082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082E2LogArgument = N3.frac (16642785683975739494796875599012540891601) (97949780433508304960567109672690025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97949780433508304960567109672690025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97949780433508304960567109672690024999999 rfl
  have hInt7 : (0 : Int) * 97949780433508304960567109672690025000000 < (16642785683975739494796875599012540891601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16642785683975739494796875599012540891600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G010082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G010082E2LogPositive.lo = N3.frac (-1948860251619) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G010082E2LogPositive.hi = N3.frac (-1948860249599) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G010082E2LogValue.lo = N3.frac (-1948860251619) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G010082E2LogValue.hi = N3.frac (-1948860249599) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1948860251619 : Int) * 1099511627776 = (-1948860251619 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G010082E2LogPositive.lo = q11EdgeS001G010082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1948860249599 : Int) * 1099511627776 = (-1948860249599 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G010082E2LogPositive.hi = q11EdgeS001G010082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G010082E2AtanMagnitude : Rat := ((125990919071724405449 : Rat) / 27732183387500000000)
def q11EdgeS001G010082E2AtanReduced : Rat := ((27732183387500000000 : Rat) / 125990919071724405449)
def q11EdgeS001G010082E2AtanRatio : Rat := ((-15062185521724405449 : Rat) / 531695859674397621796)
def q11EdgeS001G010082E2AtanDown : Rat := ((-121670299 : Rat) / 4294967296)
def q11EdgeS001G010082E2AtanUp : Rat := ((-31147596543 : Rat) / 1099511627776)
def q11EdgeS001G010082E2AtanIndex : Nat := 1
theorem q11EdgeS001G010082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G010082E2AtanArgument = q11EdgeS001G010082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G010082E2AtanArgument = N3.frac (125990919071724405449) (27732183387500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt5 : (0 : Int) * 27732183387500000000 ≤ (125990919071724405449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125990919071724405449 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G010082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G010082E2AtanMagnitude = N3.frac (125990919071724405449) (27732183387500000000) := rfl
  have hInt8 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (125990919071724405449 : Int) * 27732183387500000000 = (125990919071724405449 : Int) * 27732183387500000000 := rfl
  have hBridge11 : q11EdgeS001G010082E2AtanArgument = q11EdgeS001G010082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G010082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G010082E2AtanMagnitude = q11EdgeS001G010082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G010082E2AtanMagnitude = N3.frac (125990919071724405449) (27732183387500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt5 : (1 : Int) * 27732183387500000000 < (125990919071724405449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98258735684224405448 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G010082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (125990919071724405449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (125990919071724405449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 27732183387500000000 * (125990919071724405449 : Int) = (27732183387500000000 : Int) * 1 * (125990919071724405449 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G010082E2AtanMagnitude) = N3.frac (27732183387500000000) (125990919071724405449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G010082E2AtanReduced = N3.frac (27732183387500000000) (125990919071724405449) := rfl
  have hInt14 : (125990919071724405449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (125990919071724405449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (27732183387500000000 : Int) * 125990919071724405449 = (27732183387500000000 : Int) * 125990919071724405449 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G010082E2AtanMagnitude) = q11EdgeS001G010082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G010082E2AtanIndex_exact : atIdx q11EdgeS001G010082E2AtanReduced = q11EdgeS001G010082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G010082E2AtanReduced = N3.frac (27732183387500000000) (125990919071724405449) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (125990919071724405449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125990919071724405448 rfl
  have hInt12 : (1 : Int) * 125990919071724405449 ≤ (27732183387500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95866548028275594551 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G010082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (125990919071724405449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125990919071724405448 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (27732183387500000000 : Int) * 8 < (3 : Int) * 125990919071724405449 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156115290115173216346 rfl
  have hBridge25 : q11EdgeS001G010082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G010082E2AtanIndex]
theorem q11EdgeS001G010082E2AtanRatio_exact : (q11EdgeS001G010082E2AtanReduced - (q11EdgeS001G010082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G010082E2AtanReduced * ((q11EdgeS001G010082E2AtanIndex : Rat) / 4)) = q11EdgeS001G010082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G010082E2AtanReduced = N3.frac (27732183387500000000) (125990919071724405449) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G010082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G010082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G010082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G010082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (125990919071724405449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (503963676286897621796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((27732183387500000000 : Int) * 4 - (1 : Int) * 125990919071724405449) * (503963676286897621796 : Int) = (-15062185521724405449 : Int) * 125990919071724405449 * 4 := rfl
  have hBridge16 : (q11EdgeS001G010082E2AtanReduced - ((q11EdgeS001G010082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-15062185521724405449) (503963676286897621796) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (125990919071724405449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125990919071724405449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27732183387500000000 : Int) * (1 : Int) * (125990919071724405449 : Int) = (6933045846875000000 : Int) * 125990919071724405449 * 4 := rfl
  have hBridge22 : (q11EdgeS001G010082E2AtanReduced * ((q11EdgeS001G010082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (6933045846875000000) (125990919071724405449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (125990919071724405449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125990919071724405449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 125990919071724405449 + (6933045846875000000 : Int) * 1) * (125990919071724405449 : Int) = (132923964918599405449 : Int) * 1 * 125990919071724405449 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G010082E2AtanReduced * ((q11EdgeS001G010082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (132923964918599405449) (125990919071724405449) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (503963676286897621796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (125990919071724405449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (531695859674397621796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (132923964918599405449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-15062185521724405449 : Int) * 125990919071724405449 * (531695859674397621796 : Int) = (-15062185521724405449 : Int) * 503963676286897621796 * (132923964918599405449 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G010082E2AtanReduced - ((q11EdgeS001G010082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G010082E2AtanReduced * ((q11EdgeS001G010082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-15062185521724405449) (531695859674397621796) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G010082E2AtanRatio = N3.frac (-15062185521724405449) (531695859674397621796) := rfl
  have hInt35 : (531695859674397621796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (531695859674397621796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-15062185521724405449 : Int) * 531695859674397621796 = (-15062185521724405449 : Int) * 531695859674397621796 := rfl
  have hBridge38 : ((q11EdgeS001G010082E2AtanReduced - ((q11EdgeS001G010082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G010082E2AtanReduced * ((q11EdgeS001G010082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G010082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G010082E2AtanDown_exact : rdn q11EdgeS001G010082E2AtanRatio = q11EdgeS001G010082E2AtanDown := by
  have hBridge1 : q11EdgeS001G010082E2AtanRatio = N3.frac (-15062185521724405449) (531695859674397621796) := rfl
  have hInt2 : 0 < (531695859674397621796 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-31147596544 : Int) * 531695859674397621796 ≤ (-15062185521724405449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 398075484239114521600 rfl
  have hInt4 : (-15062185521724405449 : Int) * 1099511627776 < ((-31147596544 : Int)+1) * 531695859674397621796 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133620375435283100195 rfl
  have hBridge5 : (rdn q11EdgeS001G010082E2AtanRatio) = N3.frac (-31147596544) 1099511627776 := root129_rdn_cert (-31147596544 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G010082E2AtanDown = N3.frac (-121670299) (4294967296) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-31147596544 : Int) * 4294967296 = (-121670299 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G010082E2AtanRatio) = q11EdgeS001G010082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G010082E2AtanUp_exact : rup q11EdgeS001G010082E2AtanRatio = q11EdgeS001G010082E2AtanUp := by
  have hBridge1 : q11EdgeS001G010082E2AtanRatio = N3.frac (-15062185521724405449) (531695859674397621796) := rfl
  have hInt2 : 0 < (531695859674397621796 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-31147596543 : Int)-1) * 531695859674397621796 < (-15062185521724405449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 398075484239114521599 rfl
  have hInt4 : (-15062185521724405449 : Int) * 1099511627776 ≤ (-31147596543 : Int) * 531695859674397621796 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133620375435283100196 rfl
  have hBridge5 : (rup q11EdgeS001G010082E2AtanRatio) = N3.frac (-31147596543) 1099511627776 := root129_rup_cert (-31147596543 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G010082E2AtanUp = N3.frac (-31147596543) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-31147596543 : Int) * 1099511627776 = (-31147596543 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G010082E2AtanRatio) = q11EdgeS001G010082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G010082E2AtanH0 : Rat := ((7399216192539117016461842658911722235653609585365482207274787239256942581672222859920210515034469213 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G010082E2AtanH1 : Rat := ((133675503564811510829287804488192953186334455807977259310784086074929614742212827 : Rat) / (3465 * 2 ^ 256))
def q11EdgeS001G010082E2AtanH2 : Rat := ((4347539532603173094177376147219073677796585575299542945195053 : Rat) / (3465 * 2 ^ 192))
def q11EdgeS001G010082E2AtanH3 : Rat := ((33666941020958113071266572571521647223375 : Rat) / (693 * 2 ^ 128))
def q11EdgeS001G010082E2AtanH4 : Rat := ((202780951855876323167 : Rat) / (99 * 2 ^ 64))
def q11EdgeS001G010082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G010082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G010082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G010082E2AtanP1 : Rat := ((14803661658749401 : Rat) / (1 * 2 ^ 64))
def q11EdgeS001G010082E2AtanP2 : Rat := ((219148398506727066664895317858801 : Rat) / (1 * 2 ^ 128))
def q11EdgeS001G010082E2AtanP3 : Rat := ((3244198744550369960847260522055794237650761328201 : Rat) / (1 * 2 ^ 192))
def q11EdgeS001G010082E2AtanP4 : Rat := ((48026020568063254022474343583723322375137049726288016007373157601 : Rat) / (1 * 2 ^ 256))
def q11EdgeS001G010082E2AtanP5 : Rat := ((710960959305748120730944881026779555881175677039539377435170223960256414137347001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G010082E2AtanP6 : Rat := ((10524825494142196607734930616791399007402778400109328965267327674133014794819653061555929637896401 : Rat) / (1 * 2 ^ 384))
theorem q11EdgeS001G010082E2AtanH6_exact : hsum (-q11EdgeS001G010082E2AtanDown ^ 2) 6 0 = q11EdgeS001G010082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G010082E2AtanDown = N3.frac (-121670299) (4294967296) := rfl
  have hInt2 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121670299 : Int) * (-121670299 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (14803661658749401 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS001G010082E2AtanDown * q11EdgeS001G010082E2AtanDown) = N3.frac (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082E2AtanDown ^ 2) = (q11EdgeS001G010082E2AtanDown * q11EdgeS001G010082E2AtanDown) := pow_two q11EdgeS001G010082E2AtanDown
  have hBridge8 : (q11EdgeS001G010082E2AtanDown ^ 2) = N3.frac (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082E2AtanDown ^ 2)) = N3.frac (-14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G010082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G010082E2AtanH5_exact : hsum (-q11EdgeS001G010082E2AtanDown ^ 2) 5 1 = q11EdgeS001G010082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G010082E2AtanDown = N3.frac (-121670299) (4294967296) := rfl
  have hInt2 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121670299 : Int) * (-121670299 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (14803661658749401 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS001G010082E2AtanDown * q11EdgeS001G010082E2AtanDown) = N3.frac (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082E2AtanDown ^ 2) = (q11EdgeS001G010082E2AtanDown * q11EdgeS001G010082E2AtanDown) := pow_two q11EdgeS001G010082E2AtanDown
  have hBridge8 : (q11EdgeS001G010082E2AtanDown ^ 2) = N3.frac (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082E2AtanDown ^ 2)) = N3.frac (-14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14803661658749401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G010082E2AtanDown ^ 2)) * q11EdgeS001G010082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G010082E2AtanDown ^ 2)) * q11EdgeS001G010082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G010082E2AtanDown ^ 2)) * q11EdgeS001G010082E2AtanH6)) = q11EdgeS001G010082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082E2AtanDown ^ 2) 5 0 q11EdgeS001G010082E2AtanH6 q11EdgeS001G010082E2AtanH5 q11EdgeS001G010082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b88546dee28acf48 : q11EdgeS001G010082E2AtanH4 = N3.frac (202780951855876323167) (((99 * 2 ^ 64 : Nat) : Int)) := by simp only [q11EdgeS001G010082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082E2AtanH4_exact : hsum (-q11EdgeS001G010082E2AtanDown ^ 2) 4 2 = q11EdgeS001G010082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G010082E2AtanDown = N3.frac (-121670299) (4294967296) := rfl
  have hInt2 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121670299 : Int) * (-121670299 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (14803661658749401 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS001G010082E2AtanDown * q11EdgeS001G010082E2AtanDown) = N3.frac (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082E2AtanDown ^ 2) = (q11EdgeS001G010082E2AtanDown * q11EdgeS001G010082E2AtanDown) := pow_two q11EdgeS001G010082E2AtanDown
  have hBridge8 : (q11EdgeS001G010082E2AtanDown ^ 2) = N3.frac (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082E2AtanDown ^ 2)) = N3.frac (-14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082E2AtanH4 = N3.frac (202780951855876323167) (((99 * 2 ^ 64 : Nat) : Int)) := root158SharedFracBridge_b88546dee28acf48
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14803661658749401 : Int) * (1 : Int) * (((11 * 2 ^ 64 : Nat) : Int) : Int) = (-14803661658749401 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G010082E2AtanDown ^ 2)) * q11EdgeS001G010082E2AtanH5) = N3.frac (-14803661658749401) (((11 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 64 : Nat) : Int) + (-14803661658749401 : Int) * 9) * (((99 * 2 ^ 64 : Nat) : Int) : Int) = (202780951855876323167 : Int) * 9 * ((11 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G010082E2AtanDown ^ 2)) * q11EdgeS001G010082E2AtanH5)) = N3.frac (202780951855876323167) (((99 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (202780951855876323167 : Int) * ((99 * 2 ^ 64 : Nat) : Int) = (202780951855876323167 : Int) * ((99 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G010082E2AtanDown ^ 2)) * q11EdgeS001G010082E2AtanH5)) = q11EdgeS001G010082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082E2AtanDown ^ 2) 4 1 q11EdgeS001G010082E2AtanH5 q11EdgeS001G010082E2AtanH4 q11EdgeS001G010082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3e581e2dd2f68d89 : q11EdgeS001G010082E2AtanH3 = N3.frac (33666941020958113071266572571521647223375) (((693 * 2 ^ 128 : Nat) : Int)) := by simp only [q11EdgeS001G010082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082E2AtanH3_exact : hsum (-q11EdgeS001G010082E2AtanDown ^ 2) 3 3 = q11EdgeS001G010082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G010082E2AtanDown = N3.frac (-121670299) (4294967296) := rfl
  have hInt2 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121670299 : Int) * (-121670299 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (14803661658749401 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS001G010082E2AtanDown * q11EdgeS001G010082E2AtanDown) = N3.frac (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082E2AtanDown ^ 2) = (q11EdgeS001G010082E2AtanDown * q11EdgeS001G010082E2AtanDown) := pow_two q11EdgeS001G010082E2AtanDown
  have hBridge8 : (q11EdgeS001G010082E2AtanDown ^ 2) = N3.frac (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082E2AtanDown ^ 2)) = N3.frac (-14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082E2AtanH3 = N3.frac (33666941020958113071266572571521647223375) (((693 * 2 ^ 128 : Nat) : Int)) := root158SharedFracBridge_3e581e2dd2f68d89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082E2AtanH4 = N3.frac (202780951855876323167) (((99 * 2 ^ 64 : Nat) : Int)) := root158SharedFracBridge_b88546dee28acf48
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14803661658749401 : Int) * (202780951855876323167 : Int) * (((99 * 2 ^ 128 : Nat) : Int) : Int) = (-3001900602113544515359080603343672967 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * ((99 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082E2AtanDown ^ 2)) * q11EdgeS001G010082E2AtanH4) = N3.frac (-3001900602113544515359080603343672967) (((99 * 2 ^ 128 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 128 : Nat) : Int) + (-3001900602113544515359080603343672967 : Int) * 7) * (((693 * 2 ^ 128 : Nat) : Int) : Int) = (33666941020958113071266572571521647223375 : Int) * 7 * ((99 * 2 ^ 128 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G010082E2AtanDown ^ 2)) * q11EdgeS001G010082E2AtanH4)) = N3.frac (33666941020958113071266572571521647223375) (((693 * 2 ^ 128 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (33666941020958113071266572571521647223375 : Int) * ((693 * 2 ^ 128 : Nat) : Int) = (33666941020958113071266572571521647223375 : Int) * ((693 * 2 ^ 128 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G010082E2AtanDown ^ 2)) * q11EdgeS001G010082E2AtanH4)) = q11EdgeS001G010082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082E2AtanDown ^ 2) 3 2 q11EdgeS001G010082E2AtanH4 q11EdgeS001G010082E2AtanH3 q11EdgeS001G010082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d57b9a3c2e30842a : q11EdgeS001G010082E2AtanH2 = N3.frac (4347539532603173094177376147219073677796585575299542945195053) (((3465 * 2 ^ 192 : Nat) : Int)) := by simp only [q11EdgeS001G010082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082E2AtanH2_exact : hsum (-q11EdgeS001G010082E2AtanDown ^ 2) 2 4 = q11EdgeS001G010082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G010082E2AtanDown = N3.frac (-121670299) (4294967296) := rfl
  have hInt2 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121670299 : Int) * (-121670299 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (14803661658749401 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS001G010082E2AtanDown * q11EdgeS001G010082E2AtanDown) = N3.frac (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082E2AtanDown ^ 2) = (q11EdgeS001G010082E2AtanDown * q11EdgeS001G010082E2AtanDown) := pow_two q11EdgeS001G010082E2AtanDown
  have hBridge8 : (q11EdgeS001G010082E2AtanDown ^ 2) = N3.frac (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082E2AtanDown ^ 2)) = N3.frac (-14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082E2AtanH2 = N3.frac (4347539532603173094177376147219073677796585575299542945195053) (((3465 * 2 ^ 192 : Nat) : Int)) := root158SharedFracBridge_d57b9a3c2e30842a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082E2AtanH3 = N3.frac (33666941020958113071266572571521647223375) (((693 * 2 ^ 128 : Nat) : Int)) := root158SharedFracBridge_3e581e2dd2f68d89
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14803661658749401 : Int) * (33666941020958113071266572571521647223375 : Int) * (((693 * 2 ^ 192 : Nat) : Int) : Int) = (-498394003959335032165184612767829712469349542806594448375 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * ((693 * 2 ^ 128 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082E2AtanDown ^ 2)) * q11EdgeS001G010082E2AtanH3) = N3.frac (-498394003959335032165184612767829712469349542806594448375) (((693 * 2 ^ 192 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 192 : Nat) : Int) + (-498394003959335032165184612767829712469349542806594448375 : Int) * 5) * (((3465 * 2 ^ 192 : Nat) : Int) : Int) = (4347539532603173094177376147219073677796585575299542945195053 : Int) * 5 * ((693 * 2 ^ 192 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G010082E2AtanDown ^ 2)) * q11EdgeS001G010082E2AtanH3)) = N3.frac (4347539532603173094177376147219073677796585575299542945195053) (((3465 * 2 ^ 192 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4347539532603173094177376147219073677796585575299542945195053 : Int) * ((3465 * 2 ^ 192 : Nat) : Int) = (4347539532603173094177376147219073677796585575299542945195053 : Int) * ((3465 * 2 ^ 192 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G010082E2AtanDown ^ 2)) * q11EdgeS001G010082E2AtanH3)) = q11EdgeS001G010082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082E2AtanDown ^ 2) 2 3 q11EdgeS001G010082E2AtanH3 q11EdgeS001G010082E2AtanH2 q11EdgeS001G010082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d8a1cbcec49f0d3d : q11EdgeS001G010082E2AtanH1 = N3.frac (133675503564811510829287804488192953186334455807977259310784086074929614742212827) (((3465 * 2 ^ 256 : Nat) : Int)) := by simp only [q11EdgeS001G010082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082E2AtanH1_exact : hsum (-q11EdgeS001G010082E2AtanDown ^ 2) 1 5 = q11EdgeS001G010082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G010082E2AtanDown = N3.frac (-121670299) (4294967296) := rfl
  have hInt2 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121670299 : Int) * (-121670299 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (14803661658749401 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS001G010082E2AtanDown * q11EdgeS001G010082E2AtanDown) = N3.frac (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082E2AtanDown ^ 2) = (q11EdgeS001G010082E2AtanDown * q11EdgeS001G010082E2AtanDown) := pow_two q11EdgeS001G010082E2AtanDown
  have hBridge8 : (q11EdgeS001G010082E2AtanDown ^ 2) = N3.frac (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082E2AtanDown ^ 2)) = N3.frac (-14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082E2AtanH1 = N3.frac (133675503564811510829287804488192953186334455807977259310784086074929614742212827) (((3465 * 2 ^ 256 : Nat) : Int)) := root158SharedFracBridge_d8a1cbcec49f0d3d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082E2AtanH2 = N3.frac (4347539532603173094177376147219073677796585575299542945195053) (((3465 * 2 ^ 192 : Nat) : Int)) := root158SharedFracBridge_d57b9a3c2e30842a
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14803661658749401 : Int) * (4347539532603173094177376147219073677796585575299542945195053 : Int) * (((3465 * 2 ^ 256 : Nat) : Int) : Int) = (-64359504288694884936683196841580384192376480837592154789423454210049991913253 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * ((3465 * 2 ^ 192 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082E2AtanDown ^ 2)) * q11EdgeS001G010082E2AtanH2) = N3.frac (-64359504288694884936683196841580384192376480837592154789423454210049991913253) (((3465 * 2 ^ 256 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 256 : Nat) : Int) + (-64359504288694884936683196841580384192376480837592154789423454210049991913253 : Int) * 3) * (((3465 * 2 ^ 256 : Nat) : Int) : Int) = (133675503564811510829287804488192953186334455807977259310784086074929614742212827 : Int) * 3 * ((3465 * 2 ^ 256 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G010082E2AtanDown ^ 2)) * q11EdgeS001G010082E2AtanH2)) = N3.frac (133675503564811510829287804488192953186334455807977259310784086074929614742212827) (((3465 * 2 ^ 256 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (133675503564811510829287804488192953186334455807977259310784086074929614742212827 : Int) * ((3465 * 2 ^ 256 : Nat) : Int) = (133675503564811510829287804488192953186334455807977259310784086074929614742212827 : Int) * ((3465 * 2 ^ 256 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G010082E2AtanDown ^ 2)) * q11EdgeS001G010082E2AtanH2)) = q11EdgeS001G010082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082E2AtanDown ^ 2) 1 4 q11EdgeS001G010082E2AtanH2 q11EdgeS001G010082E2AtanH1 q11EdgeS001G010082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b379706aa580594f : q11EdgeS001G010082E2AtanH0 = N3.frac (7399216192539117016461842658911722235653609585365482207274787239256942581672222859920210515034469213) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G010082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082E2AtanH0_exact : hsum (-q11EdgeS001G010082E2AtanDown ^ 2) 0 6 = q11EdgeS001G010082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G010082E2AtanDown = N3.frac (-121670299) (4294967296) := rfl
  have hInt2 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121670299 : Int) * (-121670299 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (14803661658749401 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS001G010082E2AtanDown * q11EdgeS001G010082E2AtanDown) = N3.frac (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082E2AtanDown ^ 2) = (q11EdgeS001G010082E2AtanDown * q11EdgeS001G010082E2AtanDown) := pow_two q11EdgeS001G010082E2AtanDown
  have hBridge8 : (q11EdgeS001G010082E2AtanDown ^ 2) = N3.frac (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082E2AtanDown ^ 2)) = N3.frac (-14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082E2AtanH0 = N3.frac (7399216192539117016461842658911722235653609585365482207274787239256942581672222859920210515034469213) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b379706aa580594f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082E2AtanH1 = N3.frac (133675503564811510829287804488192953186334455807977259310784086074929614742212827) (((3465 * 2 ^ 256 : Nat) : Int)) := root158SharedFracBridge_d8a1cbcec49f0d3d
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14803661658749401 : Int) * (133675503564811510829287804488192953186334455807977259310784086074929614742212827 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1978886926836419036907552965775841444761584600319640591711931847048768157696645909353116200766627 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * ((3465 * 2 ^ 256 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082E2AtanDown ^ 2)) * q11EdgeS001G010082E2AtanH1) = N3.frac (-1978886926836419036907552965775841444761584600319640591711931847048768157696645909353116200766627) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1978886926836419036907552965775841444761584600319640591711931847048768157696645909353116200766627 : Int) * 1) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (7399216192539117016461842658911722235653609585365482207274787239256942581672222859920210515034469213 : Int) * 1 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G010082E2AtanDown ^ 2)) * q11EdgeS001G010082E2AtanH1)) = N3.frac (7399216192539117016461842658911722235653609585365482207274787239256942581672222859920210515034469213) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7399216192539117016461842658911722235653609585365482207274787239256942581672222859920210515034469213 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (7399216192539117016461842658911722235653609585365482207274787239256942581672222859920210515034469213 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G010082E2AtanDown ^ 2)) * q11EdgeS001G010082E2AtanH1)) = q11EdgeS001G010082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082E2AtanDown ^ 2) 0 5 q11EdgeS001G010082E2AtanH1 q11EdgeS001G010082E2AtanH0 q11EdgeS001G010082E2AtanH1_exact hBridge33
theorem q11EdgeS001G010082E2AtanP0_exact : (q11EdgeS001G010082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G010082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G010082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G010082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fd2362eff6480b0c : q11EdgeS001G010082E2AtanP1 = N3.frac (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := by simp only [q11EdgeS001G010082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082E2AtanP1_exact : (q11EdgeS001G010082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G010082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G010082E2AtanP1 = N3.frac (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := root158SharedFracBridge_fd2362eff6480b0c
  have hBridge2 : q11EdgeS001G010082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G010082E2AtanDown = N3.frac (-121670299) (4294967296) := rfl
  have hInt4 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121670299 : Int) * (-121670299 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (14803661658749401 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS001G010082E2AtanDown * q11EdgeS001G010082E2AtanDown) = N3.frac (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082E2AtanDown ^ 2) = (q11EdgeS001G010082E2AtanDown * q11EdgeS001G010082E2AtanDown) := pow_two q11EdgeS001G010082E2AtanDown
  have hBridge10 : (q11EdgeS001G010082E2AtanDown ^ 2) = N3.frac (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14803661658749401 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (14803661658749401 : Int) * 1 * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082E2AtanP0 * (q11EdgeS001G010082E2AtanDown ^ 2)) = N3.frac (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14803661658749401 : Int) * ((1 * 2 ^ 64 : Nat) : Int) = (14803661658749401 : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082E2AtanP0 * (q11EdgeS001G010082E2AtanDown ^ 2)) = q11EdgeS001G010082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082E2AtanDown ^ 2) 0 q11EdgeS001G010082E2AtanP0 q11EdgeS001G010082E2AtanP1 q11EdgeS001G010082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a5f1c3d2c1f4885e : q11EdgeS001G010082E2AtanP2 = N3.frac (219148398506727066664895317858801) (((1 * 2 ^ 128 : Nat) : Int)) := by simp only [q11EdgeS001G010082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082E2AtanP2_exact : (q11EdgeS001G010082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G010082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G010082E2AtanP2 = N3.frac (219148398506727066664895317858801) (((1 * 2 ^ 128 : Nat) : Int)) := root158SharedFracBridge_a5f1c3d2c1f4885e
  have hBridge2 : q11EdgeS001G010082E2AtanP1 = N3.frac (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := root158SharedFracBridge_fd2362eff6480b0c
  have hBridge3 : q11EdgeS001G010082E2AtanDown = N3.frac (-121670299) (4294967296) := rfl
  have hInt4 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121670299 : Int) * (-121670299 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (14803661658749401 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS001G010082E2AtanDown * q11EdgeS001G010082E2AtanDown) = N3.frac (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082E2AtanDown ^ 2) = (q11EdgeS001G010082E2AtanDown * q11EdgeS001G010082E2AtanDown) := pow_two q11EdgeS001G010082E2AtanDown
  have hBridge10 : (q11EdgeS001G010082E2AtanDown ^ 2) = N3.frac (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14803661658749401 : Int) * (14803661658749401 : Int) * (((1 * 2 ^ 128 : Nat) : Int) : Int) = (219148398506727066664895317858801 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082E2AtanP1 * (q11EdgeS001G010082E2AtanDown ^ 2)) = N3.frac (219148398506727066664895317858801) (((1 * 2 ^ 128 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (219148398506727066664895317858801 : Int) * ((1 * 2 ^ 128 : Nat) : Int) = (219148398506727066664895317858801 : Int) * ((1 * 2 ^ 128 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082E2AtanP1 * (q11EdgeS001G010082E2AtanDown ^ 2)) = q11EdgeS001G010082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082E2AtanDown ^ 2) 1 q11EdgeS001G010082E2AtanP1 q11EdgeS001G010082E2AtanP2 q11EdgeS001G010082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_131c3057cdf5b596 : q11EdgeS001G010082E2AtanP3 = N3.frac (3244198744550369960847260522055794237650761328201) (((1 * 2 ^ 192 : Nat) : Int)) := by simp only [q11EdgeS001G010082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082E2AtanP3_exact : (q11EdgeS001G010082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G010082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G010082E2AtanP3 = N3.frac (3244198744550369960847260522055794237650761328201) (((1 * 2 ^ 192 : Nat) : Int)) := root158SharedFracBridge_131c3057cdf5b596
  have hBridge2 : q11EdgeS001G010082E2AtanP2 = N3.frac (219148398506727066664895317858801) (((1 * 2 ^ 128 : Nat) : Int)) := root158SharedFracBridge_a5f1c3d2c1f4885e
  have hBridge3 : q11EdgeS001G010082E2AtanDown = N3.frac (-121670299) (4294967296) := rfl
  have hInt4 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121670299 : Int) * (-121670299 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (14803661658749401 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS001G010082E2AtanDown * q11EdgeS001G010082E2AtanDown) = N3.frac (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082E2AtanDown ^ 2) = (q11EdgeS001G010082E2AtanDown * q11EdgeS001G010082E2AtanDown) := pow_two q11EdgeS001G010082E2AtanDown
  have hBridge10 : (q11EdgeS001G010082E2AtanDown ^ 2) = N3.frac (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (219148398506727066664895317858801 : Int) * (14803661658749401 : Int) * (((1 * 2 ^ 192 : Nat) : Int) : Int) = (3244198744550369960847260522055794237650761328201 : Int) * ((1 * 2 ^ 128 : Nat) : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082E2AtanP2 * (q11EdgeS001G010082E2AtanDown ^ 2)) = N3.frac (3244198744550369960847260522055794237650761328201) (((1 * 2 ^ 192 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3244198744550369960847260522055794237650761328201 : Int) * ((1 * 2 ^ 192 : Nat) : Int) = (3244198744550369960847260522055794237650761328201 : Int) * ((1 * 2 ^ 192 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082E2AtanP2 * (q11EdgeS001G010082E2AtanDown ^ 2)) = q11EdgeS001G010082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082E2AtanDown ^ 2) 2 q11EdgeS001G010082E2AtanP2 q11EdgeS001G010082E2AtanP3 q11EdgeS001G010082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_537433bf4fe48ed7 : q11EdgeS001G010082E2AtanP4 = N3.frac (48026020568063254022474343583723322375137049726288016007373157601) (((1 * 2 ^ 256 : Nat) : Int)) := by simp only [q11EdgeS001G010082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082E2AtanP4_exact : (q11EdgeS001G010082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G010082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G010082E2AtanP4 = N3.frac (48026020568063254022474343583723322375137049726288016007373157601) (((1 * 2 ^ 256 : Nat) : Int)) := root158SharedFracBridge_537433bf4fe48ed7
  have hBridge2 : q11EdgeS001G010082E2AtanP3 = N3.frac (3244198744550369960847260522055794237650761328201) (((1 * 2 ^ 192 : Nat) : Int)) := root158SharedFracBridge_131c3057cdf5b596
  have hBridge3 : q11EdgeS001G010082E2AtanDown = N3.frac (-121670299) (4294967296) := rfl
  have hInt4 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121670299 : Int) * (-121670299 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (14803661658749401 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS001G010082E2AtanDown * q11EdgeS001G010082E2AtanDown) = N3.frac (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082E2AtanDown ^ 2) = (q11EdgeS001G010082E2AtanDown * q11EdgeS001G010082E2AtanDown) := pow_two q11EdgeS001G010082E2AtanDown
  have hBridge10 : (q11EdgeS001G010082E2AtanDown ^ 2) = N3.frac (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3244198744550369960847260522055794237650761328201 : Int) * (14803661658749401 : Int) * (((1 * 2 ^ 256 : Nat) : Int) : Int) = (48026020568063254022474343583723322375137049726288016007373157601 : Int) * ((1 * 2 ^ 192 : Nat) : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082E2AtanP3 * (q11EdgeS001G010082E2AtanDown ^ 2)) = N3.frac (48026020568063254022474343583723322375137049726288016007373157601) (((1 * 2 ^ 256 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48026020568063254022474343583723322375137049726288016007373157601 : Int) * ((1 * 2 ^ 256 : Nat) : Int) = (48026020568063254022474343583723322375137049726288016007373157601 : Int) * ((1 * 2 ^ 256 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082E2AtanP3 * (q11EdgeS001G010082E2AtanDown ^ 2)) = q11EdgeS001G010082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082E2AtanDown ^ 2) 3 q11EdgeS001G010082E2AtanP3 q11EdgeS001G010082E2AtanP4 q11EdgeS001G010082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d493e923d6248130 : q11EdgeS001G010082E2AtanP5 = N3.frac (710960959305748120730944881026779555881175677039539377435170223960256414137347001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G010082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082E2AtanP5_exact : (q11EdgeS001G010082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G010082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G010082E2AtanP5 = N3.frac (710960959305748120730944881026779555881175677039539377435170223960256414137347001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d493e923d6248130
  have hBridge2 : q11EdgeS001G010082E2AtanP4 = N3.frac (48026020568063254022474343583723322375137049726288016007373157601) (((1 * 2 ^ 256 : Nat) : Int)) := root158SharedFracBridge_537433bf4fe48ed7
  have hBridge3 : q11EdgeS001G010082E2AtanDown = N3.frac (-121670299) (4294967296) := rfl
  have hInt4 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121670299 : Int) * (-121670299 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (14803661658749401 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS001G010082E2AtanDown * q11EdgeS001G010082E2AtanDown) = N3.frac (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082E2AtanDown ^ 2) = (q11EdgeS001G010082E2AtanDown * q11EdgeS001G010082E2AtanDown) := pow_two q11EdgeS001G010082E2AtanDown
  have hBridge10 : (q11EdgeS001G010082E2AtanDown ^ 2) = N3.frac (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48026020568063254022474343583723322375137049726288016007373157601 : Int) * (14803661658749401 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (710960959305748120730944881026779555881175677039539377435170223960256414137347001 : Int) * ((1 * 2 ^ 256 : Nat) : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082E2AtanP4 * (q11EdgeS001G010082E2AtanDown ^ 2)) = N3.frac (710960959305748120730944881026779555881175677039539377435170223960256414137347001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (710960959305748120730944881026779555881175677039539377435170223960256414137347001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (710960959305748120730944881026779555881175677039539377435170223960256414137347001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082E2AtanP4 * (q11EdgeS001G010082E2AtanDown ^ 2)) = q11EdgeS001G010082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082E2AtanDown ^ 2) 4 q11EdgeS001G010082E2AtanP4 q11EdgeS001G010082E2AtanP5 q11EdgeS001G010082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b73ea3895eb4841e : q11EdgeS001G010082E2AtanP6 = N3.frac (10524825494142196607734930616791399007402778400109328965267327674133014794819653061555929637896401) (((1 * 2 ^ 384 : Nat) : Int)) := by simp only [q11EdgeS001G010082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082E2AtanP6_exact : (q11EdgeS001G010082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G010082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G010082E2AtanP6 = N3.frac (10524825494142196607734930616791399007402778400109328965267327674133014794819653061555929637896401) (((1 * 2 ^ 384 : Nat) : Int)) := root158SharedFracBridge_b73ea3895eb4841e
  have hBridge2 : q11EdgeS001G010082E2AtanP5 = N3.frac (710960959305748120730944881026779555881175677039539377435170223960256414137347001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d493e923d6248130
  have hBridge3 : q11EdgeS001G010082E2AtanDown = N3.frac (-121670299) (4294967296) := rfl
  have hInt4 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121670299 : Int) * (-121670299 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (14803661658749401 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS001G010082E2AtanDown * q11EdgeS001G010082E2AtanDown) = N3.frac (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082E2AtanDown ^ 2) = (q11EdgeS001G010082E2AtanDown * q11EdgeS001G010082E2AtanDown) := pow_two q11EdgeS001G010082E2AtanDown
  have hBridge10 : (q11EdgeS001G010082E2AtanDown ^ 2) = N3.frac (14803661658749401) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 384 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 384 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (710960959305748120730944881026779555881175677039539377435170223960256414137347001 : Int) * (14803661658749401 : Int) * (((1 * 2 ^ 384 : Nat) : Int) : Int) = (10524825494142196607734930616791399007402778400109328965267327674133014794819653061555929637896401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082E2AtanP5 * (q11EdgeS001G010082E2AtanDown ^ 2)) = N3.frac (10524825494142196607734930616791399007402778400109328965267327674133014794819653061555929637896401) (((1 * 2 ^ 384 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 384 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 384 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 384 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 384 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10524825494142196607734930616791399007402778400109328965267327674133014794819653061555929637896401 : Int) * ((1 * 2 ^ 384 : Nat) : Int) = (10524825494142196607734930616791399007402778400109328965267327674133014794819653061555929637896401 : Int) * ((1 * 2 ^ 384 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082E2AtanP5 * (q11EdgeS001G010082E2AtanDown ^ 2)) = q11EdgeS001G010082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082E2AtanDown ^ 2) 5 q11EdgeS001G010082E2AtanP5 q11EdgeS001G010082E2AtanP6 q11EdgeS001G010082E2AtanP5_exact hBridge19
def q11EdgeS001G010082E2AtanSeries : QI := ⟨((-215890417888105824947127621934098861417001097624535743175661982640081691193856975313422125596958086898808108351579782757309874531 : Rat) / (45045 * 2 ^ 416)), ((-215890417881172764902641673370986333572605454224984796994743976957376042200840427899809807912427718529906379510654646434803613341 : Rat) / (45045 * 2 ^ 416))⟩
def q11EdgeS001G010082E2AtanShifted : QI := ⟨((157506662581630366995619829919559531153819948166750668974193692105541360543360798300435726707952758934184188851538516472766348333761606442482189 : Rat) / (4295825958251953125 * 2 ^ 416)), ((157506662582291555126926660212600835064263027564459854191414198394269901471689042887855021963999537268813428945615122033599101631241388042814963 : Rat) / (4295825958251953125 * 2 ^ 416))⟩
def q11EdgeS001G010082E2AtanPositive : QI := ⟨((984437190789572818167584406750263195646378488062992813932885817595753887278765492823513887305843009841914868058551724588731372821075747143350797 : Rat) / (4295825958251953125 * 2 ^ 416)), ((984437190790234006302526157223255274476229407432666863833830748804419689867576770245788603566069432289421994869456574168846321692977791582406131 : Rat) / (4295825958251953125 * 2 ^ 416))⟩
def q11EdgeS001G010082E2AtanValue : QI := ⟨((93055700375 : Rat) / 68719476736), ((744445603001 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_b324ebcafe13b318 : q11EdgeS001G010082E2AtanSeries.lo = N3.frac (-215890417888105824947127621934098861417001097624535743175661982640081691193856975313422125596958086898808108351579782757309874531) (((45045 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS001G010082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ffd2d55976bb577f : q11EdgeS001G010082E2AtanSeries.hi = N3.frac (-215890417881172764902641673370986333572605454224984796994743976957376042200840427899809807912427718529906379510654646434803613341) (((45045 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS001G010082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082E2AtanSeries_exact : atser q11EdgeS001G010082E2AtanRatio = q11EdgeS001G010082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G010082E2AtanRatio q11EdgeS001G010082E2AtanDown q11EdgeS001G010082E2AtanUp q11EdgeS001G010082E2AtanH0 q11EdgeS001G010082E2AtanP6 q11EdgeS001G010082E2AtanSeries
    q11EdgeS001G010082E2AtanDown_exact q11EdgeS001G010082E2AtanUp_exact q11EdgeS001G010082E2AtanH0_exact q11EdgeS001G010082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082E2AtanDown = N3.frac (-121670299) (4294967296) := rfl
  have hBridge5 : q11EdgeS001G010082E2AtanUp = N3.frac (-31147596543) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G010082E2AtanH0 = N3.frac (7399216192539117016461842658911722235653609585365482207274787239256942581672222859920210515034469213) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b379706aa580594f
  have hBridge7 : q11EdgeS001G010082E2AtanP6 = N3.frac (10524825494142196607734930616791399007402778400109328965267327674133014794819653061555929637896401) (((1 * 2 ^ 384 : Nat) : Int)) := root158SharedFracBridge_b73ea3895eb4841e
  have hInt8 : 0 < (4294967296 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4294967295 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-121670299 : Int) * 1 < (0 : Int) * 4294967296 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121670298 rfl
  have hBridge11 : q11EdgeS001G010082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 352 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 352 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-121670299 : Int) * (7399216192539117016461842658911722235653609585365482207274787239256942581672222859920210515034469213 : Int) * (((3465 * 2 ^ 352 : Nat) : Int) : Int) = (-900264846511875936588900318400744259016923138680684244438303338561776741737891275361127129507187864452004687 : Int) * 4294967296 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G010082E2AtanDown * q11EdgeS001G010082E2AtanH0) = N3.frac (-900264846511875936588900318400744259016923138680684244438303338561776741737891275361127129507187864452004687) (((3465 * 2 ^ 352 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS001G010082E2AtanDown) = N3.frac (121670299) (4294967296) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-121670299) (4294967296))
  have hInt18 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 384 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 384 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (121670299 : Int) * (10524825494142196607734930616791399007402778400109328965267327674133014794819653061555929637896401 : Int) * (((1 * 2 ^ 416 : Nat) : Int) : Int) = (1280558664795103809779894720889263937858999261372043687893436373042738475857130839075775364265816840693899 : Int) * 4294967296 * ((1 * 2 ^ 384 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS001G010082E2AtanDown) * q11EdgeS001G010082E2AtanP6) = N3.frac (1280558664795103809779894720889263937858999261372043687893436373042738475857130839075775364265816840693899) (((1 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1280558664795103809779894720889263937858999261372043687893436373042738475857130839075775364265816840693899 : Int) * 1 * (((13 * 2 ^ 416 : Nat) : Int) : Int) = (1280558664795103809779894720889263937858999261372043687893436373042738475857130839075775364265816840693899 : Int) * ((1 * 2 ^ 416 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS001G010082E2AtanDown) * q11EdgeS001G010082E2AtanP6) / (13 : Rat)) = N3.frac (1280558664795103809779894720889263937858999261372043687893436373042738475857130839075775364265816840693899) (((13 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 352 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 352 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-900264846511875936588900318400744259016923138680684244438303338561776741737891275361127129507187864452004687 : Int) * ((13 * 2 ^ 416 : Nat) : Int) - (1280558664795103809779894720889263937858999261372043687893436373042738475857130839075775364265816840693899 : Int) * ((3465 * 2 ^ 352 : Nat) : Int)) * (((45045 * 2 ^ 416 : Nat) : Int) : Int) = (-215890417888105824947127621934098861417001097624535743175661982640081691193856975313422125596958086898808108351579782757309874531 : Int) * ((3465 * 2 ^ 352 : Nat) : Int) * ((13 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS001G010082E2AtanDown * q11EdgeS001G010082E2AtanH0) - (((-q11EdgeS001G010082E2AtanDown) * q11EdgeS001G010082E2AtanP6) / (13 : Rat))) = N3.frac (-215890417888105824947127621934098861417001097624535743175661982640081691193856975313422125596958086898808108351579782757309874531) (((45045 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 352 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 352 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-900264846511875936588900318400744259016923138680684244438303338561776741737891275361127129507187864452004687 : Int) * ((13 * 2 ^ 416 : Nat) : Int) + (1280558664795103809779894720889263937858999261372043687893436373042738475857130839075775364265816840693899 : Int) * ((3465 * 2 ^ 352 : Nat) : Int)) * (((45045 * 2 ^ 416 : Nat) : Int) : Int) = (-215890417888105824938253350387068792015226427208773144086299117758773428436755461248235947959268170184012985077217672051301154461 : Int) * ((3465 * 2 ^ 352 : Nat) : Int) * ((13 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS001G010082E2AtanDown * q11EdgeS001G010082E2AtanH0) + (((-q11EdgeS001G010082E2AtanDown) * q11EdgeS001G010082E2AtanP6) / (13 : Rat))) = N3.frac (-215890417888105824938253350387068792015226427208773144086299117758773428436755461248235947959268170184012985077217672051301154461) (((45045 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-31147596543 : Int) * 4294967296 - (-121670299 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 4294967296 := rfl
  have hBridge44 : (q11EdgeS001G010082E2AtanUp - q11EdgeS001G010082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-215890417888105824938253350387068792015226427208773144086299117758773428436755461248235947959268170184012985077217672051301154461 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 416 : Nat) : Int)) * (((45045 * 2 ^ 416 : Nat) : Int) : Int) = (-215890417881172764902641673370986333572605454224984796994743976957376042200840427899809807912427718529906379510654646434803613341 : Int) * ((45045 * 2 ^ 416 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS001G010082E2AtanDown * q11EdgeS001G010082E2AtanH0) + (((-q11EdgeS001G010082E2AtanDown) * q11EdgeS001G010082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G010082E2AtanUp - q11EdgeS001G010082E2AtanDown)) = N3.frac (-215890417881172764902641673370986333572605454224984796994743976957376042200840427899809807912427718529906379510654646434803613341) (((45045 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS001G010082E2AtanSeries.lo = N3.frac (-215890417888105824947127621934098861417001097624535743175661982640081691193856975313422125596958086898808108351579782757309874531) (((45045 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_b324ebcafe13b318
  have hBridge53 : q11EdgeS001G010082E2AtanSeries.hi = N3.frac (-215890417881172764902641673370986333572605454224984796994743976957376042200840427899809807912427718529906379510654646434803613341) (((45045 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_ffd2d55976bb577f
  have hInt54 : (((45045 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-215890417888105824947127621934098861417001097624535743175661982640081691193856975313422125596958086898808108351579782757309874531 : Int) * ((45045 * 2 ^ 416 : Nat) : Int) = (-215890417888105824947127621934098861417001097624535743175661982640081691193856975313422125596958086898808108351579782757309874531 : Int) * ((45045 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS001G010082E2AtanDown * q11EdgeS001G010082E2AtanH0) - (((-q11EdgeS001G010082E2AtanDown) * q11EdgeS001G010082E2AtanP6) / (13 : Rat))) = q11EdgeS001G010082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-215890417881172764902641673370986333572605454224984796994743976957376042200840427899809807912427718529906379510654646434803613341 : Int) * ((45045 * 2 ^ 416 : Nat) : Int) = (-215890417881172764902641673370986333572605454224984796994743976957376042200840427899809807912427718529906379510654646434803613341 : Int) * ((45045 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS001G010082E2AtanDown * q11EdgeS001G010082E2AtanH0) + (((-q11EdgeS001G010082E2AtanDown) * q11EdgeS001G010082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G010082E2AtanUp - q11EdgeS001G010082E2AtanDown)) = q11EdgeS001G010082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_1880c8b30147fed7 : q11EdgeS001G010082E2AtanShifted.lo = N3.frac (157506662581630366995619829919559531153819948166750668974193692105541360543360798300435726707952758934184188851538516472766348333761606442482189) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS001G010082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2352ebb982293e9a : q11EdgeS001G010082E2AtanShifted.hi = N3.frac (157506662582291555126926660212600835064263027564459854191414198394269901471689042887855021963999537268813428945615122033599101631241388042814963) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS001G010082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082E2AtanShifted_exact : atanS q11EdgeS001G010082E2AtanReduced = q11EdgeS001G010082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G010082E2AtanReduced q11EdgeS001G010082E2AtanRatio q11EdgeS001G010082E2AtanIndex q11EdgeS001G010082E2AtanSeries q11EdgeS001G010082E2AtanShifted
    q11EdgeS001G010082E2AtanIndex_exact q11EdgeS001G010082E2AtanRatio_exact q11EdgeS001G010082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G010082E2AtanSeries.lo = N3.frac (-215890417888105824947127621934098861417001097624535743175661982640081691193856975313422125596958086898808108351579782757309874531) (((45045 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_b324ebcafe13b318
  have hBridge9 : q11EdgeS001G010082E2AtanSeries.hi = N3.frac (-215890417881172764902641673370986333572605454224984796994743976957376042200840427899809807912427718529906379510654646434803613341) (((45045 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_ffd2d55976bb577f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 416 : Nat) : Int) + (-215890417888105824947127621934098861417001097624535743175661982640081691193856975313422125596958086898808108351579782757309874531 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) = (157506662581630366995619829919559531153819948166750668974193692105541360543360798300435726707952758934184188851538516472766348333761606442482189 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G010082E2AtanSeries.lo) = N3.frac (157506662581630366995619829919559531153819948166750668974193692105541360543360798300435726707952758934184188851538516472766348333761606442482189) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 416 : Nat) : Int) + (-215890417881172764902641673370986333572605454224984796994743976957376042200840427899809807912427718529906379510654646434803613341 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) = (157506662582291555126926660212600835064263027564459854191414198394269901471689042887855021963999537268813428945615122033599101631241388042814963 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G010082E2AtanSeries.hi) = N3.frac (157506662582291555126926660212600835064263027564459854191414198394269901471689042887855021963999537268813428945615122033599101631241388042814963) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G010082E2AtanShifted.lo = N3.frac (157506662581630366995619829919559531153819948166750668974193692105541360543360798300435726707952758934184188851538516472766348333761606442482189) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_1880c8b30147fed7
  have hBridge21 : q11EdgeS001G010082E2AtanShifted.hi = N3.frac (157506662582291555126926660212600835064263027564459854191414198394269901471689042887855021963999537268813428945615122033599101631241388042814963) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_2352ebb982293e9a
  have hInt22 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (157506662581630366995619829919559531153819948166750668974193692105541360543360798300435726707952758934184188851538516472766348333761606442482189 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) = (157506662581630366995619829919559531153819948166750668974193692105541360543360798300435726707952758934184188851538516472766348333761606442482189 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G010082E2AtanSeries.lo) = q11EdgeS001G010082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (157506662582291555126926660212600835064263027564459854191414198394269901471689042887855021963999537268813428945615122033599101631241388042814963 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) = (157506662582291555126926660212600835064263027564459854191414198394269901471689042887855021963999537268813428945615122033599101631241388042814963 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G010082E2AtanSeries.hi) = q11EdgeS001G010082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G010082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a4e2fa86d044de66 : q11EdgeS001G010082E2AtanPositive.lo = N3.frac (984437190789572818167584406750263195646378488062992813932885817595753887278765492823513887305843009841914868058551724588731372821075747143350797) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS001G010082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e360f19496b9e258 : q11EdgeS001G010082E2AtanPositive.hi = N3.frac (984437190790234006302526157223255274476229407432666863833830748804419689867576770245788603566069432289421994869456574168846321692977791582406131) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS001G010082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082E2AtanPositive_exact : atanP q11EdgeS001G010082E2AtanMagnitude = q11EdgeS001G010082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G010082E2AtanMagnitude q11EdgeS001G010082E2AtanReduced q11EdgeS001G010082E2AtanShifted q11EdgeS001G010082E2AtanPositive
    q11EdgeS001G010082E2AtanReduced_exact q11EdgeS001G010082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082E2AtanMagnitude = N3.frac (125990919071724405449) (27732183387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt7 : (1 : Int) * 27732183387500000000 < (125990919071724405449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98258735684224405448 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G010082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G010082E2AtanShifted.lo = N3.frac (157506662581630366995619829919559531153819948166750668974193692105541360543360798300435726707952758934184188851538516472766348333761606442482189) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_1880c8b30147fed7
  have hBridge24 : q11EdgeS001G010082E2AtanShifted.hi = N3.frac (157506662582291555126926660212600835064263027564459854191414198394269901471689042887855021963999537268813428945615122033599101631241388042814963) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_2352ebb982293e9a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) - (157506662582291555126926660212600835064263027564459854191414198394269901471689042887855021963999537268813428945615122033599101631241388042814963 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) = (984437190789572818167584406750263195646378488062992813932885817595753887278765492823513887305843009841914868058551724588731372821075747143350797 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G010082E2AtanShifted.hi) = N3.frac (984437190789572818167584406750263195646378488062992813932885817595753887278765492823513887305843009841914868058551724588731372821075747143350797) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) - (157506662581630366995619829919559531153819948166750668974193692105541360543360798300435726707952758934184188851538516472766348333761606442482189 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) = (984437190790234006302526157223255274476229407432666863833830748804419689867576770245788603566069432289421994869456574168846321692977791582406131 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G010082E2AtanShifted.lo) = N3.frac (984437190790234006302526157223255274476229407432666863833830748804419689867576770245788603566069432289421994869456574168846321692977791582406131) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G010082E2AtanPositive.lo = N3.frac (984437190789572818167584406750263195646378488062992813932885817595753887278765492823513887305843009841914868058551724588731372821075747143350797) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_a4e2fa86d044de66
  have hBridge46 : q11EdgeS001G010082E2AtanPositive.hi = N3.frac (984437190790234006302526157223255274476229407432666863833830748804419689867576770245788603566069432289421994869456574168846321692977791582406131) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_e360f19496b9e258
  have hInt47 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (984437190789572818167584406750263195646378488062992813932885817595753887278765492823513887305843009841914868058551724588731372821075747143350797 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) = (984437190789572818167584406750263195646378488062992813932885817595753887278765492823513887305843009841914868058551724588731372821075747143350797 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G010082E2AtanShifted.hi) = q11EdgeS001G010082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (984437190790234006302526157223255274476229407432666863833830748804419689867576770245788603566069432289421994869456574168846321692977791582406131 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) = (984437190790234006302526157223255274476229407432666863833830748804419689867576770245788603566069432289421994869456574168846321692977791582406131 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G010082E2AtanShifted.lo) = q11EdgeS001G010082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G010082E2AtanValue_exact : atanI q11EdgeS001G010082E2AtanArgument = q11EdgeS001G010082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G010082E2AtanArgument q11EdgeS001G010082E2AtanMagnitude q11EdgeS001G010082E2AtanPositive q11EdgeS001G010082E2AtanValue
    q11EdgeS001G010082E2AtanMagnitude_exact q11EdgeS001G010082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082E2AtanArgument = N3.frac (125990919071724405449) (27732183387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt7 : (0 : Int) * 27732183387500000000 ≤ (125990919071724405449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125990919071724405449 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G010082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G010082E2AtanPositive.lo = N3.frac (984437190789572818167584406750263195646378488062992813932885817595753887278765492823513887305843009841914868058551724588731372821075747143350797) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_a4e2fa86d044de66
  have hBridge10 : q11EdgeS001G010082E2AtanPositive.hi = N3.frac (984437190790234006302526157223255274476229407432666863833830748804419689867576770245788603566069432289421994869456574168846321692977791582406131) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_e360f19496b9e258
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 416) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1488891206000 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) ≤ (984437190789572818167584406750263195646378488062992813932885817595753887278765492823513887305843009841914868058551724588731372821075747143350797 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 146625912786064281102454846119649749162422470708917716754656437602793319449223609831924360923920385989341340724904315828119940981016824456937472 rfl
  have hInt13 : (984437190789572818167584406750263195646378488062992813932885817595753887278765492823513887305843009841914868058551724588731372821075747143350797 : Int) * 1099511627776 < ((1488891206000 : Int)+1) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 580358123204090702779113148273323187582462513278534615341950129368290881386705212743652982441728417867097774159548251916392059018983175543062527 rfl
  have hBridge14 : (rdn q11EdgeS001G010082E2AtanPositive.lo) = N3.frac (1488891206000) 1099511627776 := root129_rdn_cert (1488891206000 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 416) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1488891206002 : Int)-1) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) < (984437190790234006302526157223255274476229407432666863833830748804419689867576770245788603566069432289421994869456574168846321692977791582406131 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 146625919311890902723225371090170507977979983855678258434529592241071562044485383186435969141858495351745135125069303419639731389035938532294655 rfl
  have hInt17 : (984437190790234006302526157223255274476229407432666863833830748804419689867576770245788603566069432289421994869456574168846321692977791582406131 : Int) * 1099511627776 ≤ (1488891206002 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 580358116678264081158342623302802428766905000131774073662076974730012638791443439389141374223790308504693979759383264324872268610964061467705344 rfl
  have hBridge18 : (rup q11EdgeS001G010082E2AtanPositive.hi) = N3.frac (1488891206002) 1099511627776 := root129_rup_cert (1488891206002 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G010082E2AtanValue.lo = N3.frac (93055700375) (68719476736) := rfl
  have hBridge20 : q11EdgeS001G010082E2AtanValue.hi = N3.frac (744445603001) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1488891206000 : Int) * 68719476736 = (93055700375 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G010082E2AtanPositive.lo) = q11EdgeS001G010082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1488891206002 : Int) * 549755813888 = (744445603001 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G010082E2AtanPositive.hi) = q11EdgeS001G010082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G010082E2 : EV := ⟨⟨((-87871089217 : Rat) / 137438953472), ((-43935544583 : Rat) / 68719476736)⟩, ⟨((-1948860251619 : Rat) / 2199023255552), ((-1948860249599 : Rat) / 2199023255552)⟩, ⟨((93055700375 : Rat) / 68719476736), ((744445603001 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G010082E2AtU_exact : edge q11EdgeS001G010082E2U q11EdgeS001G010082Y = q11EdgeS001G010082E2 := by
  refine q11Edge082_exact q11EdgeS001G010082E2U q11EdgeS001G010082Y q11EdgeS001G010082E2LogArgument q11EdgeS001G010082E2AtanArgument q11EdgeS001G010082E2LogValue q11EdgeS001G010082E2AtanValue q11EdgeS001G010082E2
    q11EdgeS001G010082E2LogArgument_exact q11EdgeS001G010082E2AtanArgument_exact q11EdgeS001G010082E2LogValue_exact q11EdgeS001G010082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082E2U = N3.frac (125990919071724405449) (312969296311169005000) := rfl
  have hBridge5 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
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
  have hInt17 : 0 < (312969296311169005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312969296311169004999 rfl
  have hInt18 : (0 : Int) * 312969296311169005000 ≤ (125990919071724405449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125990919071724405449 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G010082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62593859262233801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62593859262233800 rfl
  have hInt22 : (0 : Int) * 62593859262233801 ≤ (5546436677500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5546436677500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G010082E2LogValue.lo = N3.frac (-1948860251619) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G010082E2LogValue.hi = N3.frac (-1948860249599) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1948860251619 : Int) * (2199023255552 : Int) = (-1948860251619 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082E2LogValue.lo) = N3.frac (-1948860251619) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1948860249599 : Int) * (2199023255552 : Int) = (-1948860249599 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082E2LogValue.hi) = N3.frac (-1948860249599) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G010082E2AtanValue.lo = N3.frac (93055700375) (68719476736) := rfl
  have hBridge37 : q11EdgeS001G010082E2AtanValue.hi = N3.frac (744445603001) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1948860251619 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4147883507171 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4147883507171) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688226760862005409793976565760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (125990919071724405449 : Int) * (-4147883507171 : Int) * (688226760862005409793976565760000 : Int) = (-522595655270921858572552902974779 : Int) * 312969296311169005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082E2LogValue.lo) - (1 : Rat))) = N3.frac (-522595655270921858572552902974779) (688226760862005409793976565760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (134419289230860431600386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5546436677500000 : Int) * (93055700375 : Int) * (134419289230860431600386048 : Int) = (16128985925323453251953125 : Int) * 62593859262233801 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS001G010082Y * q11EdgeS001G010082E2AtanValue.lo) = N3.frac (16128985925323453251953125) (134419289230860431600386048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688226760862005409793976565760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (134419289230860431600386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688226760862005409793976565760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-522595655270921858572552902974779 : Int) * 134419289230860431600386048 + (16128985925323453251953125 : Int) * 688226760862005409793976565760000) * (688226760862005409793976565760000 : Int) = (-440015247333265777922552902974779 : Int) * 688226760862005409793976565760000 * 134419289230860431600386048 := rfl
  have hBridge57 : ((q11EdgeS001G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082E2AtanValue.lo)) = N3.frac (-440015247333265777922552902974779) (688226760862005409793976565760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1948860249599 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4147883505151 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4147883505151) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (688226760862005409793976565760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (125990919071724405449 : Int) * (-4147883505151 : Int) * (688226760862005409793976565760000 : Int) = (-522595655016420202047669603967799 : Int) * 312969296311169005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082E2LogValue.hi) - (1 : Rat))) = N3.frac (-522595655016420202047669603967799) (688226760862005409793976565760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075354313846883452803088384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5546436677500000 : Int) * (744445603001 : Int) * (1075354313846883452803088384 : Int) = (129031887402760952161796875 : Int) * 62593859262233801 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G010082Y * q11EdgeS001G010082E2AtanValue.hi) = N3.frac (129031887402760952161796875) (1075354313846883452803088384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (688226760862005409793976565760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075354313846883452803088384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (688226760862005409793976565760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-522595655016420202047669603967799 : Int) * 1075354313846883452803088384 + (129031887402760952161796875 : Int) * 688226760862005409793976565760000) * (688226760862005409793976565760000 : Int) = (-440015247078653192664119603967799 : Int) * 688226760862005409793976565760000 * 1075354313846883452803088384 := rfl
  have hBridge77 : ((q11EdgeS001G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082E2AtanValue.hi)) = N3.frac (-440015247078653192664119603967799) (688226760862005409793976565760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688226760862005409793976565760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-702968713736 : Int) * 688226760862005409793976565760000 ≤ (-440015247333265777922552902974779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199310878684217181560368315498496 rfl
  have hInt80 : (-440015247333265777922552902974779 : Int) * 1099511627776 < ((-702968713736 : Int)+1) * 688226760862005409793976565760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 488915882177788228233608250261503 rfl
  have hBridge81 : (rdn ((q11EdgeS001G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082E2AtanValue.lo))) = N3.frac (-702968713736) 1099511627776 := root129_rdn_cert (-702968713736 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (688226760862005409793976565760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-702968713328 : Int)-1) * 688226760862005409793976565760000 < (-440015247078653192664119603967799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40517277603593618098210237054975 rfl
  have hInt84 : (-440015247078653192664119603967799 : Int) * 1099511627776 ≤ (-702968713328 : Int) * 688226760862005409793976565760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 647709483258411791695766328705024 rfl
  have hBridge85 : (rup ((q11EdgeS001G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082E2AtanValue.hi))) = N3.frac (-702968713328) 1099511627776 := root129_rup_cert (-702968713328 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G010082E2.g.lo = N3.frac (-87871089217) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-702968713736 : Int) * 137438953472 = (-87871089217 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082E2AtanValue.lo))) = q11EdgeS001G010082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G010082E2.g.hi = N3.frac (-43935544583) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-702968713328 : Int) * 68719476736 = (-43935544583 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082E2AtanValue.hi))) = q11EdgeS001G010082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G010082E2.l.lo = N3.frac (-1948860251619) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1948860251619 : Int) * 2199023255552 = (-1948860251619 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082E2LogValue.lo) = q11EdgeS001G010082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G010082E2.l.hi = N3.frac (-1948860249599) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1948860249599 : Int) * 2199023255552 = (-1948860249599 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082E2LogValue.hi) = q11EdgeS001G010082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G010082E2.a.lo = N3.frac (93055700375) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (93055700375 : Int) * 68719476736 = (93055700375 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS001G010082E2AtanValue.lo = q11EdgeS001G010082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G010082E2.a.hi = N3.frac (744445603001) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (744445603001 : Int) * 549755813888 = (744445603001 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G010082E2AtanValue.hi = q11EdgeS001G010082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G010082E2_exact : edge (q11EdgeS001G010082X - 2) q11EdgeS001G010082Y = q11EdgeS001G010082E2 := by
  rw [q11EdgeS001G010082E2U_exact]
  exact q11EdgeS001G010082E2AtU_exact

end Li2Lean.P0.Q11Data
end
