/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G021.Coordinates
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
def q11EdgeS001G021082E2U : Rat := ((3212869589670892441 : Rat) / 8017826439554045000)
def q11EdgeS001G021082E2LogArgument : Rat := ((11070400053554947839807850165390938481 : Rat) / 64285540814811894020098475862025000000)
def q11EdgeS001G021082E2AtanArgument : Rat := ((3212869589670892441 : Rat) / 864794226000000000)
theorem q11EdgeS001G021082E2U_exact : q11EdgeS001G021082X - 2 = q11EdgeS001G021082E2U := by
  have hBridge1 : q11EdgeS001G021082X = N3.frac (19248522468778982441) (8017826439554045000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19248522468778982441 : Int) * 1 - (2 : Int) * 8017826439554045000) * (8017826439554045000 : Int) = (3212869589670892441 : Int) * 8017826439554045000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G021082X - (2 : Rat)) = N3.frac (3212869589670892441) (8017826439554045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G021082E2U = N3.frac (3212869589670892441) (8017826439554045000) := rfl
  have hInt9 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3212869589670892441 : Int) * 8017826439554045000 = (3212869589670892441 : Int) * 8017826439554045000 := rfl
  have hBridge12 : (q11EdgeS001G021082X - (2 : Rat)) = q11EdgeS001G021082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G021082E2LogArgument_exact : q11EdgeS001G021082E2U ^ 2 + q11EdgeS001G021082Y ^ 2 = q11EdgeS001G021082E2LogArgument := by
  have hBridge1 : q11EdgeS001G021082E2U = N3.frac (3212869589670892441) (8017826439554045000) := rfl
  have hInt2 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3212869589670892441 : Int) * (3212869589670892441 : Int) * (64285540814811894020098475862025000000 : Int) = (10322531000232008763807850165390938481 : Int) * 8017826439554045000 * 8017826439554045000 := rfl
  have hBridge6 : (q11EdgeS001G021082E2U * q11EdgeS001G021082E2U) = N3.frac (10322531000232008763807850165390938481) (64285540814811894020098475862025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082E2U ^ 2) = (q11EdgeS001G021082E2U * q11EdgeS001G021082E2U) := pow_two q11EdgeS001G021082E2U
  have hBridge8 : (q11EdgeS001G021082E2U ^ 2) = N3.frac (10322531000232008763807850165390938481) (64285540814811894020098475862025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
  have hInt10 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2571421632592475760803939034481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (172958845200000 : Int) * (172958845200000 : Int) * (2571421632592475760803939034481 : Int) = (29914762132917563040000000000 : Int) * 1603565287910809 * 1603565287910809 := rfl
  have hBridge14 : (q11EdgeS001G021082Y * q11EdgeS001G021082Y) = N3.frac (29914762132917563040000000000) (2571421632592475760803939034481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G021082Y ^ 2) = (q11EdgeS001G021082Y * q11EdgeS001G021082Y) := pow_two q11EdgeS001G021082Y
  have hBridge16 : (q11EdgeS001G021082Y ^ 2) = N3.frac (29914762132917563040000000000) (2571421632592475760803939034481) := hBridge15.trans hBridge14
  have hInt17 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2571421632592475760803939034481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((10322531000232008763807850165390938481 : Int) * 2571421632592475760803939034481 + (29914762132917563040000000000 : Int) * 64285540814811894020098475862025000000) * (64285540814811894020098475862025000000 : Int) = (11070400053554947839807850165390938481 : Int) * 64285540814811894020098475862025000000 * 2571421632592475760803939034481 := rfl
  have hBridge21 : ((q11EdgeS001G021082E2U ^ 2) + (q11EdgeS001G021082Y ^ 2)) = N3.frac (11070400053554947839807850165390938481) (64285540814811894020098475862025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G021082E2LogArgument = N3.frac (11070400053554947839807850165390938481) (64285540814811894020098475862025000000) := rfl
  have hInt23 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11070400053554947839807850165390938481 : Int) * 64285540814811894020098475862025000000 = (11070400053554947839807850165390938481 : Int) * 64285540814811894020098475862025000000 := rfl
  have hBridge26 : ((q11EdgeS001G021082E2U ^ 2) + (q11EdgeS001G021082Y ^ 2)) = q11EdgeS001G021082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G021082E2AtanArgument_exact : q11EdgeS001G021082E2U / q11EdgeS001G021082Y = q11EdgeS001G021082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G021082E2U = N3.frac (3212869589670892441) (8017826439554045000) := rfl
  have hBridge2 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
  have hInt3 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (172958845200000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3212869589670892441 : Int) * 1603565287910809 * (864794226000000000 : Int) = (3212869589670892441 : Int) * 8017826439554045000 * (172958845200000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G021082E2U / q11EdgeS001G021082Y) = N3.frac (3212869589670892441) (864794226000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G021082E2AtanArgument = N3.frac (3212869589670892441) (864794226000000000) := rfl
  have hInt10 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3212869589670892441 : Int) * 864794226000000000 = (3212869589670892441 : Int) * 864794226000000000 := rfl
  have hBridge13 : (q11EdgeS001G021082E2U / q11EdgeS001G021082Y) = q11EdgeS001G021082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G021082E2LogK : Int := -2
def q11EdgeS001G021082E2LogDown : Rat := ((757373022221 : Rat) / 1099511627776)
def q11EdgeS001G021082E2LogUp : Rat := ((378686511111 : Rat) / 549755813888)
def q11EdgeS001G021082E2LogY : Rat := ((-342138605555 : Rat) / 1856884649997)
theorem q11EdgeS001G021082E2LogK_exact : logRed q11EdgeS001G021082E2LogArgument = q11EdgeS001G021082E2LogK := by
  have hBridge1 : q11EdgeS001G021082E2LogArgument = N3.frac (11070400053554947839807850165390938481) (64285540814811894020098475862025000000) := rfl
  have hInt2 : (64285540814811894020098475862025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5697972180529888976112705898277939921 : Int) * 11070400053554947839807850165390938481 + (-981228916066905470100259251845173261 : Int) * 64285540814811894020098475862025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G021082E2LogArgument.num = (11070400053554947839807850165390938481 : Int) ∧ q11EdgeS001G021082E2LogArgument.den = (64285540814811894020098475862025000000 : Nat) := N3.canonical hInt2 (5697972180529888976112705898277939921) (-981228916066905470100259251845173261) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 123 ≤ 11070400053554947839807850165390938481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (11070400053554947839807850165390938481 : Nat) < 2 ^ (123 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 11070400053554947839807850165390938481 = 123 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64285540814811894020098475862025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64285540814811894020098475862025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64285540814811894020098475862025000000 = 125 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16071385203702973505024618965506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11070400053554947839807850165390938481 : Int) * 4 * (16071385203702973505024618965506250000 : Int) = (11070400053554947839807850165390938481 : Int) * 64285540814811894020098475862025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G021082E2LogArgument / pow2z (-2 : Int)) = N3.frac (11070400053554947839807850165390938481) (16071385203702973505024618965506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (16071385203702973505024618965506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16071385203702973505024618965506249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (11070400053554947839807850165390938481 : Int) * 3 ≤ (4 : Int) * 16071385203702973505024618965506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31074340654147050500674925365852184557 rfl
  have hBridge43 : (q11EdgeS001G021082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (16071385203702973505024618965506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16071385203702973505024618965506249999 rfl
  have hInt46 : (2 : Int) * 16071385203702973505024618965506250000 ≤ (11070400053554947839807850165390938481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1068429753258896509374312565160315443 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G021082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (123 : Int) - 125 = -2 := rfl
  have he : (Nat.log2 q11EdgeS001G021082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G021082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 11070400053554947839807850165390938481 : Int) - (Nat.log2 64285540814811894020098475862025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS001G021082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS001G021082E2LogDown_exact : rdn (q11EdgeS001G021082E2LogArgument / pow2z q11EdgeS001G021082E2LogK) = q11EdgeS001G021082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G021082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G021082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G021082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G021082E2LogArgument = N3.frac (11070400053554947839807850165390938481) (64285540814811894020098475862025000000) := rfl
  have hInt11 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16071385203702973505024618965506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11070400053554947839807850165390938481 : Int) * 4 * (16071385203702973505024618965506250000 : Int) = (11070400053554947839807850165390938481 : Int) * 64285540814811894020098475862025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G021082E2LogArgument / pow2z q11EdgeS001G021082E2LogK) = N3.frac (11070400053554947839807850165390938481) (16071385203702973505024618965506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (16071385203702973505024618965506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (757373022221 : Int) * 16071385203702973505024618965506250000 ≤ (11070400053554947839807850165390938481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9335510901119231497678474880205598256 rfl
  have hInt19 : (11070400053554947839807850165390938481 : Int) * 1099511627776 < ((757373022221 : Int)+1) * 16071385203702973505024618965506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6735874302583742007346144085300651743 rfl
  have hBridge20 : (rdn (q11EdgeS001G021082E2LogArgument / pow2z q11EdgeS001G021082E2LogK)) = N3.frac (757373022221) 1099511627776 := root129_rdn_cert (757373022221 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G021082E2LogDown = N3.frac (757373022221) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (757373022221 : Int) * 1099511627776 = (757373022221 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G021082E2LogArgument / pow2z q11EdgeS001G021082E2LogK)) = q11EdgeS001G021082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G021082E2LogUp_exact : rup (q11EdgeS001G021082E2LogArgument / pow2z q11EdgeS001G021082E2LogK) = q11EdgeS001G021082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS001G021082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G021082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G021082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G021082E2LogArgument = N3.frac (11070400053554947839807850165390938481) (64285540814811894020098475862025000000) := rfl
  have hInt18 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16071385203702973505024618965506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11070400053554947839807850165390938481 : Int) * 4 * (16071385203702973505024618965506250000 : Int) = (11070400053554947839807850165390938481 : Int) * 64285540814811894020098475862025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G021082E2LogArgument / pow2z q11EdgeS001G021082E2LogK) = N3.frac (11070400053554947839807850165390938481) (16071385203702973505024618965506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (16071385203702973505024618965506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((757373022222 : Int)-1) * 16071385203702973505024618965506250000 < (11070400053554947839807850165390938481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9335510901119231497678474880205598255 rfl
  have hInt26 : (11070400053554947839807850165390938481 : Int) * 1099511627776 ≤ (757373022222 : Int) * 16071385203702973505024618965506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6735874302583742007346144085300651744 rfl
  have hBridge27 : (rup (q11EdgeS001G021082E2LogArgument / pow2z q11EdgeS001G021082E2LogK)) = N3.frac (757373022222) 1099511627776 := root129_rup_cert (757373022222 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G021082E2LogUp = N3.frac (378686511111) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (757373022222 : Int) * 549755813888 = (378686511111 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G021082E2LogArgument / pow2z q11EdgeS001G021082E2LogK)) = q11EdgeS001G021082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G021082E2LogY_exact : logCoordinate q11EdgeS001G021082E2LogDown = q11EdgeS001G021082E2LogY := by
  have hBridge1 : q11EdgeS001G021082E2LogDown = N3.frac (757373022221) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((757373022221 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-342138605555 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G021082E2LogDown - (1 : Rat)) = N3.frac (-342138605555) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((757373022221 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1856884649997 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G021082E2LogDown + (1 : Rat)) = N3.frac (1856884649997) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1856884649997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1856884649997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-342138605555 : Int) * 1099511627776 * (1856884649997 : Int) = (-342138605555 : Int) * 1099511627776 * (1856884649997 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G021082E2LogDown - (1 : Rat)) / (q11EdgeS001G021082E2LogDown + (1 : Rat))) = N3.frac (-342138605555) (1856884649997) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G021082E2LogDown = ((q11EdgeS001G021082E2LogDown - (1 : Rat)) / (q11EdgeS001G021082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G021082E2LogDown = N3.frac (-342138605555) (1856884649997) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G021082E2LogY = N3.frac (-342138605555) (1856884649997) := rfl
  have hInt23 : (1856884649997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1856884649997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-342138605555 : Int) * 1856884649997 = (-342138605555 : Int) * 1856884649997 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G021082E2LogDown = q11EdgeS001G021082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G021082E2LogH0 : Rat := ((1405933471578979162202820629547390150992035544286538823413983925085411269139503094644744841811581808291586697369712344278324 : Rat) / 1389876533110932106629558621889698189971179429671473875396881348411971296688194214786336535884441989007735839791826915668399)
def q11EdgeS001G021082E2LogH1 : Rat := ((137169823903954396101543837191086657082584153259152398175452203370922268466612047775470762708556157 : Rat) / 403094033644299280223632209720762217439410680147101271224922573609000296541811224848445853503618711)
def q11EdgeS001G021082E2LogH2 : Rat := ((119817793005756184229641448764547440995787928300892631005131432944880988704 : Rat) / 584529618598369628232674631084733224614280539467967948111601305180626510395)
def q11EdgeS001G021082E2LogH3 : Rat := ((4975052971624382455273551993653705448434242024933 : Rat) / 33905227713715883210923499792135013393944527800231)
def q11EdgeS001G021082E2LogH4 : Rat := ((481256247728881135862004 : Rat) / 4214247404148810345900011)
def q11EdgeS001G021082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G021082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G021082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G021082E2LogP1 : Rat := ((117058825411119876858025 : Rat) / 3448020603394481192100009)
def q11EdgeS001G021082E2LogP2 : Rat := ((13702768606631044607309749789007639946006900625 : Rat) / 11888846081432842164869279147891498203071457800081)
def q11EdgeS001G021082E2LogP3 : Rat := ((1604029997972597832426431591757487324137426389422549569766893408765625 : Rat) / 40992986239366181720213545556591680687235258612039310646787623999680300729)
def q11EdgeS001G021082E2LogP4 : Rat := ((187765867486873299704457492349472741409431048958464686612709634841050424606804780118625390625 : Rat) / 141344661148001046312182722889098439881351796934697848351596227109649454631544195726078416163606561)
def q11EdgeS001G021082E2LogP5 : Rat := ((21979651900313371706620232369507632359820164496377057045058026813855132300951769273658869373558722970485113291015625 : Rat) / 487359303818119050376598477805478586093790189625062267996309044248353571565990179210793330764674463678037242524406840559049)
def q11EdgeS001G021082E2LogP6 : Rat := ((2572912234395972206404297681335528341988514542922254720237299459261482274971671023334546657988656453614308302430086831939409995586181640625 : Rat) / 1680424920820865129556508531337743275665901838126092630927035572151182059323683244169520389345701779568238854965579680691134916230857999623877931441)
theorem q11EdgeS001G021082E2LogH6_exact : hsum (q11EdgeS001G021082E2LogY ^ 2) 6 0 = q11EdgeS001G021082E2LogH6 := by
  have hBridge1 : q11EdgeS001G021082E2LogY = N3.frac (-342138605555) (1856884649997) := rfl
  have hInt2 : (1856884649997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1856884649997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3448020603394481192100009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-342138605555 : Int) * (-342138605555 : Int) * (3448020603394481192100009 : Int) = (117058825411119876858025 : Int) * 1856884649997 * 1856884649997 := rfl
  have hBridge6 : (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogY) = N3.frac (117058825411119876858025) (3448020603394481192100009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082E2LogY ^ 2) = (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogY) := pow_two q11EdgeS001G021082E2LogY
  have hBridge8 : (q11EdgeS001G021082E2LogY ^ 2) = N3.frac (117058825411119876858025) (3448020603394481192100009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G021082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G021082E2LogH5_exact : hsum (q11EdgeS001G021082E2LogY ^ 2) 5 1 = q11EdgeS001G021082E2LogH5 := by
  have hBridge1 : q11EdgeS001G021082E2LogY = N3.frac (-342138605555) (1856884649997) := rfl
  have hInt2 : (1856884649997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1856884649997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3448020603394481192100009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-342138605555 : Int) * (-342138605555 : Int) * (3448020603394481192100009 : Int) = (117058825411119876858025 : Int) * 1856884649997 * 1856884649997 := rfl
  have hBridge6 : (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogY) = N3.frac (117058825411119876858025) (3448020603394481192100009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082E2LogY ^ 2) = (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogY) := pow_two q11EdgeS001G021082E2LogY
  have hBridge8 : (q11EdgeS001G021082E2LogY ^ 2) = N3.frac (117058825411119876858025) (3448020603394481192100009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3448020603394481192100009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (117058825411119876858025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3448020603394481192100009 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G021082E2LogY ^ 2) * q11EdgeS001G021082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G021082E2LogY ^ 2) * q11EdgeS001G021082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G021082E2LogY ^ 2) * q11EdgeS001G021082E2LogH6)) = q11EdgeS001G021082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082E2LogY ^ 2) 5 0 q11EdgeS001G021082E2LogH6 q11EdgeS001G021082E2LogH5 q11EdgeS001G021082E2LogH6_exact hBridge32
theorem q11EdgeS001G021082E2LogH4_exact : hsum (q11EdgeS001G021082E2LogY ^ 2) 4 2 = q11EdgeS001G021082E2LogH4 := by
  have hBridge1 : q11EdgeS001G021082E2LogY = N3.frac (-342138605555) (1856884649997) := rfl
  have hInt2 : (1856884649997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1856884649997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3448020603394481192100009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-342138605555 : Int) * (-342138605555 : Int) * (3448020603394481192100009 : Int) = (117058825411119876858025 : Int) * 1856884649997 * 1856884649997 := rfl
  have hBridge6 : (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogY) = N3.frac (117058825411119876858025) (3448020603394481192100009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082E2LogY ^ 2) = (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogY) := pow_two q11EdgeS001G021082E2LogY
  have hBridge8 : (q11EdgeS001G021082E2LogY ^ 2) = N3.frac (117058825411119876858025) (3448020603394481192100009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082E2LogH4 = N3.frac (481256247728881135862004) (4214247404148810345900011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3448020603394481192100009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37928226637339293113100099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (117058825411119876858025 : Int) * (1 : Int) * (37928226637339293113100099 : Int) = (117058825411119876858025 : Int) * 3448020603394481192100009 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G021082E2LogY ^ 2) * q11EdgeS001G021082E2LogH5) = N3.frac (117058825411119876858025) (37928226637339293113100099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37928226637339293113100099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4214247404148810345900011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37928226637339293113100099 + (117058825411119876858025 : Int) * 9) * (4214247404148810345900011 : Int) = (481256247728881135862004 : Int) * 9 * 37928226637339293113100099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G021082E2LogY ^ 2) * q11EdgeS001G021082E2LogH5)) = N3.frac (481256247728881135862004) (4214247404148810345900011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4214247404148810345900011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4214247404148810345900011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (481256247728881135862004 : Int) * 4214247404148810345900011 = (481256247728881135862004 : Int) * 4214247404148810345900011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G021082E2LogY ^ 2) * q11EdgeS001G021082E2LogH5)) = q11EdgeS001G021082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082E2LogY ^ 2) 4 1 q11EdgeS001G021082E2LogH5 q11EdgeS001G021082E2LogH4 q11EdgeS001G021082E2LogH5_exact hBridge32
theorem q11EdgeS001G021082E2LogH3_exact : hsum (q11EdgeS001G021082E2LogY ^ 2) 3 3 = q11EdgeS001G021082E2LogH3 := by
  have hBridge1 : q11EdgeS001G021082E2LogY = N3.frac (-342138605555) (1856884649997) := rfl
  have hInt2 : (1856884649997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1856884649997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3448020603394481192100009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-342138605555 : Int) * (-342138605555 : Int) * (3448020603394481192100009 : Int) = (117058825411119876858025 : Int) * 1856884649997 * 1856884649997 := rfl
  have hBridge6 : (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogY) = N3.frac (117058825411119876858025) (3448020603394481192100009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082E2LogY ^ 2) = (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogY) := pow_two q11EdgeS001G021082E2LogY
  have hBridge8 : (q11EdgeS001G021082E2LogY ^ 2) = N3.frac (117058825411119876858025) (3448020603394481192100009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082E2LogH3 = N3.frac (4975052971624382455273551993653705448434242024933) (33905227713715883210923499792135013393944527800231) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082E2LogH4 = N3.frac (481256247728881135862004) (4214247404148810345900011) := rfl
  have hInt19 : (3448020603394481192100009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4214247404148810345900011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4843603959102269030131928541733573341992075400033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (117058825411119876858025 : Int) * (481256247728881135862004 : Int) * (4843603959102269030131928541733573341992075400033 : Int) = (18778430360301917877374778845733158063166660700 : Int) * 3448020603394481192100009 * 4214247404148810345900011 := rfl
  have hBridge23 : ((q11EdgeS001G021082E2LogY ^ 2) * q11EdgeS001G021082E2LogH4) = N3.frac (18778430360301917877374778845733158063166660700) (4843603959102269030131928541733573341992075400033) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4843603959102269030131928541733573341992075400033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33905227713715883210923499792135013393944527800231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4843603959102269030131928541733573341992075400033 + (18778430360301917877374778845733158063166660700 : Int) * 7) * (33905227713715883210923499792135013393944527800231 : Int) = (4975052971624382455273551993653705448434242024933 : Int) * 7 * 4843603959102269030131928541733573341992075400033 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G021082E2LogY ^ 2) * q11EdgeS001G021082E2LogH4)) = N3.frac (4975052971624382455273551993653705448434242024933) (33905227713715883210923499792135013393944527800231) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33905227713715883210923499792135013393944527800231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33905227713715883210923499792135013393944527800231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4975052971624382455273551993653705448434242024933 : Int) * 33905227713715883210923499792135013393944527800231 = (4975052971624382455273551993653705448434242024933 : Int) * 33905227713715883210923499792135013393944527800231 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G021082E2LogY ^ 2) * q11EdgeS001G021082E2LogH4)) = q11EdgeS001G021082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082E2LogY ^ 2) 3 2 q11EdgeS001G021082E2LogH4 q11EdgeS001G021082E2LogH3 q11EdgeS001G021082E2LogH4_exact hBridge32
theorem q11EdgeS001G021082E2LogH2_exact : hsum (q11EdgeS001G021082E2LogY ^ 2) 2 4 = q11EdgeS001G021082E2LogH2 := by
  have hBridge1 : q11EdgeS001G021082E2LogY = N3.frac (-342138605555) (1856884649997) := rfl
  have hInt2 : (1856884649997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1856884649997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3448020603394481192100009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-342138605555 : Int) * (-342138605555 : Int) * (3448020603394481192100009 : Int) = (117058825411119876858025 : Int) * 1856884649997 * 1856884649997 := rfl
  have hBridge6 : (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogY) = N3.frac (117058825411119876858025) (3448020603394481192100009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082E2LogY ^ 2) = (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogY) := pow_two q11EdgeS001G021082E2LogY
  have hBridge8 : (q11EdgeS001G021082E2LogY ^ 2) = N3.frac (117058825411119876858025) (3448020603394481192100009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082E2LogH2 = N3.frac (119817793005756184229641448764547440995787928300892631005131432944880988704) (584529618598369628232674631084733224614280539467967948111601305180626510395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082E2LogH3 = N3.frac (4975052971624382455273551993653705448434242024933) (33905227713715883210923499792135013393944527800231) := rfl
  have hInt19 : (3448020603394481192100009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33905227713715883210923499792135013393944527800231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116905923719673925646534926216946644922856107893593589622320261036125302079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (117058825411119876858025 : Int) * (4975052971624382455273551993653705448434242024933 : Int) * (116905923719673925646534926216946644922856107893593589622320261036125302079 : Int) = (582373857216451716621304509520159214586364081459808276562234381751137325 : Int) * 3448020603394481192100009 * 33905227713715883210923499792135013393944527800231 := rfl
  have hBridge23 : ((q11EdgeS001G021082E2LogY ^ 2) * q11EdgeS001G021082E2LogH3) = N3.frac (582373857216451716621304509520159214586364081459808276562234381751137325) (116905923719673925646534926216946644922856107893593589622320261036125302079) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116905923719673925646534926216946644922856107893593589622320261036125302079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (584529618598369628232674631084733224614280539467967948111601305180626510395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 116905923719673925646534926216946644922856107893593589622320261036125302079 + (582373857216451716621304509520159214586364081459808276562234381751137325 : Int) * 5) * (584529618598369628232674631084733224614280539467967948111601305180626510395 : Int) = (119817793005756184229641448764547440995787928300892631005131432944880988704 : Int) * 5 * 116905923719673925646534926216946644922856107893593589622320261036125302079 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G021082E2LogY ^ 2) * q11EdgeS001G021082E2LogH3)) = N3.frac (119817793005756184229641448764547440995787928300892631005131432944880988704) (584529618598369628232674631084733224614280539467967948111601305180626510395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (584529618598369628232674631084733224614280539467967948111601305180626510395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (584529618598369628232674631084733224614280539467967948111601305180626510395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (119817793005756184229641448764547440995787928300892631005131432944880988704 : Int) * 584529618598369628232674631084733224614280539467967948111601305180626510395 = (119817793005756184229641448764547440995787928300892631005131432944880988704 : Int) * 584529618598369628232674631084733224614280539467967948111601305180626510395 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G021082E2LogY ^ 2) * q11EdgeS001G021082E2LogH3)) = q11EdgeS001G021082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082E2LogY ^ 2) 2 3 q11EdgeS001G021082E2LogH3 q11EdgeS001G021082E2LogH2 q11EdgeS001G021082E2LogH3_exact hBridge32
theorem q11EdgeS001G021082E2LogH1_exact : hsum (q11EdgeS001G021082E2LogY ^ 2) 1 5 = q11EdgeS001G021082E2LogH1 := by
  have hBridge1 : q11EdgeS001G021082E2LogY = N3.frac (-342138605555) (1856884649997) := rfl
  have hInt2 : (1856884649997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1856884649997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3448020603394481192100009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-342138605555 : Int) * (-342138605555 : Int) * (3448020603394481192100009 : Int) = (117058825411119876858025 : Int) * 1856884649997 * 1856884649997 := rfl
  have hBridge6 : (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogY) = N3.frac (117058825411119876858025) (3448020603394481192100009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082E2LogY ^ 2) = (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogY) := pow_two q11EdgeS001G021082E2LogY
  have hBridge8 : (q11EdgeS001G021082E2LogY ^ 2) = N3.frac (117058825411119876858025) (3448020603394481192100009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082E2LogH1 = N3.frac (137169823903954396101543837191086657082584153259152398175452203370922268466612047775470762708556157) (403094033644299280223632209720762217439410680147101271224922573609000296541811224848445853503618711) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082E2LogH2 = N3.frac (119817793005756184229641448764547440995787928300892631005131432944880988704) (584529618598369628232674631084733224614280539467967948111601305180626510395) := rfl
  have hInt19 : (3448020603394481192100009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (584529618598369628232674631084733224614280539467967948111601305180626510395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (403094033644299280223632209720762217439410680147101271224922573609000296541811224848445853503618711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (117058825411119876858025 : Int) * (119817793005756184229641448764547440995787928300892631005131432944880988704 : Int) * (403094033644299280223632209720762217439410680147101271224922573609000296541811224848445853503618711 : Int) = (2805146022521302693666433950832584602780593210118641100478012167922169619341639492655478207349920 : Int) * 3448020603394481192100009 * 584529618598369628232674631084733224614280539467967948111601305180626510395 := rfl
  have hBridge23 : ((q11EdgeS001G021082E2LogY ^ 2) * q11EdgeS001G021082E2LogH2) = N3.frac (2805146022521302693666433950832584602780593210118641100478012167922169619341639492655478207349920) (403094033644299280223632209720762217439410680147101271224922573609000296541811224848445853503618711) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (403094033644299280223632209720762217439410680147101271224922573609000296541811224848445853503618711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (403094033644299280223632209720762217439410680147101271224922573609000296541811224848445853503618711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 403094033644299280223632209720762217439410680147101271224922573609000296541811224848445853503618711 + (2805146022521302693666433950832584602780593210118641100478012167922169619341639492655478207349920 : Int) * 3) * (403094033644299280223632209720762217439410680147101271224922573609000296541811224848445853503618711 : Int) = (137169823903954396101543837191086657082584153259152398175452203370922268466612047775470762708556157 : Int) * 3 * 403094033644299280223632209720762217439410680147101271224922573609000296541811224848445853503618711 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G021082E2LogY ^ 2) * q11EdgeS001G021082E2LogH2)) = N3.frac (137169823903954396101543837191086657082584153259152398175452203370922268466612047775470762708556157) (403094033644299280223632209720762217439410680147101271224922573609000296541811224848445853503618711) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (403094033644299280223632209720762217439410680147101271224922573609000296541811224848445853503618711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (403094033644299280223632209720762217439410680147101271224922573609000296541811224848445853503618711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (137169823903954396101543837191086657082584153259152398175452203370922268466612047775470762708556157 : Int) * 403094033644299280223632209720762217439410680147101271224922573609000296541811224848445853503618711 = (137169823903954396101543837191086657082584153259152398175452203370922268466612047775470762708556157 : Int) * 403094033644299280223632209720762217439410680147101271224922573609000296541811224848445853503618711 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G021082E2LogY ^ 2) * q11EdgeS001G021082E2LogH2)) = q11EdgeS001G021082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082E2LogY ^ 2) 1 4 q11EdgeS001G021082E2LogH2 q11EdgeS001G021082E2LogH1 q11EdgeS001G021082E2LogH2_exact hBridge32
theorem q11EdgeS001G021082E2LogH0_exact : hsum (q11EdgeS001G021082E2LogY ^ 2) 0 6 = q11EdgeS001G021082E2LogH0 := by
  have hBridge1 : q11EdgeS001G021082E2LogY = N3.frac (-342138605555) (1856884649997) := rfl
  have hInt2 : (1856884649997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1856884649997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3448020603394481192100009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-342138605555 : Int) * (-342138605555 : Int) * (3448020603394481192100009 : Int) = (117058825411119876858025 : Int) * 1856884649997 * 1856884649997 := rfl
  have hBridge6 : (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogY) = N3.frac (117058825411119876858025) (3448020603394481192100009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082E2LogY ^ 2) = (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogY) := pow_two q11EdgeS001G021082E2LogY
  have hBridge8 : (q11EdgeS001G021082E2LogY ^ 2) = N3.frac (117058825411119876858025) (3448020603394481192100009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082E2LogH0 = N3.frac (1405933471578979162202820629547390150992035544286538823413983925085411269139503094644744841811581808291586697369712344278324) (1389876533110932106629558621889698189971179429671473875396881348411971296688194214786336535884441989007735839791826915668399) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082E2LogH1 = N3.frac (137169823903954396101543837191086657082584153259152398175452203370922268466612047775470762708556157) (403094033644299280223632209720762217439410680147101271224922573609000296541811224848445853503618711) := rfl
  have hInt19 : (3448020603394481192100009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (403094033644299280223632209720762217439410680147101271224922573609000296541811224848445853503618711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1389876533110932106629558621889698189971179429671473875396881348411971296688194214786336535884441989007735839791826915668399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (117058825411119876858025 : Int) * (137169823903954396101543837191086657082584153259152398175452203370922268466612047775470762708556157 : Int) * (1389876533110932106629558621889698189971179429671473875396881348411971296688194214786336535884441989007735839791826915668399 : Int) = (16056938468047055573262007657691961020856114615064948017102576673439972451308879858408305927139819283850857577885428609925 : Int) * 3448020603394481192100009 * 403094033644299280223632209720762217439410680147101271224922573609000296541811224848445853503618711 := rfl
  have hBridge23 : ((q11EdgeS001G021082E2LogY ^ 2) * q11EdgeS001G021082E2LogH1) = N3.frac (16056938468047055573262007657691961020856114615064948017102576673439972451308879858408305927139819283850857577885428609925) (1389876533110932106629558621889698189971179429671473875396881348411971296688194214786336535884441989007735839791826915668399) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1389876533110932106629558621889698189971179429671473875396881348411971296688194214786336535884441989007735839791826915668399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1389876533110932106629558621889698189971179429671473875396881348411971296688194214786336535884441989007735839791826915668399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1389876533110932106629558621889698189971179429671473875396881348411971296688194214786336535884441989007735839791826915668399 + (16056938468047055573262007657691961020856114615064948017102576673439972451308879858408305927139819283850857577885428609925 : Int) * 1) * (1389876533110932106629558621889698189971179429671473875396881348411971296688194214786336535884441989007735839791826915668399 : Int) = (1405933471578979162202820629547390150992035544286538823413983925085411269139503094644744841811581808291586697369712344278324 : Int) * 1 * 1389876533110932106629558621889698189971179429671473875396881348411971296688194214786336535884441989007735839791826915668399 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G021082E2LogY ^ 2) * q11EdgeS001G021082E2LogH1)) = N3.frac (1405933471578979162202820629547390150992035544286538823413983925085411269139503094644744841811581808291586697369712344278324) (1389876533110932106629558621889698189971179429671473875396881348411971296688194214786336535884441989007735839791826915668399) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1389876533110932106629558621889698189971179429671473875396881348411971296688194214786336535884441989007735839791826915668399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1389876533110932106629558621889698189971179429671473875396881348411971296688194214786336535884441989007735839791826915668399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1405933471578979162202820629547390150992035544286538823413983925085411269139503094644744841811581808291586697369712344278324 : Int) * 1389876533110932106629558621889698189971179429671473875396881348411971296688194214786336535884441989007735839791826915668399 = (1405933471578979162202820629547390150992035544286538823413983925085411269139503094644744841811581808291586697369712344278324 : Int) * 1389876533110932106629558621889698189971179429671473875396881348411971296688194214786336535884441989007735839791826915668399 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G021082E2LogY ^ 2) * q11EdgeS001G021082E2LogH1)) = q11EdgeS001G021082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082E2LogY ^ 2) 0 5 q11EdgeS001G021082E2LogH1 q11EdgeS001G021082E2LogH0 q11EdgeS001G021082E2LogH1_exact hBridge32
theorem q11EdgeS001G021082E2LogP0_exact : (q11EdgeS001G021082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G021082E2LogP0 := by
  have hBridge1 : q11EdgeS001G021082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G021082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G021082E2LogP1_exact : (q11EdgeS001G021082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G021082E2LogP1 := by
  have hBridge1 : q11EdgeS001G021082E2LogP1 = N3.frac (117058825411119876858025) (3448020603394481192100009) := rfl
  have hBridge2 : q11EdgeS001G021082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G021082E2LogY = N3.frac (-342138605555) (1856884649997) := rfl
  have hInt4 : (1856884649997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1856884649997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3448020603394481192100009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-342138605555 : Int) * (-342138605555 : Int) * (3448020603394481192100009 : Int) = (117058825411119876858025 : Int) * 1856884649997 * 1856884649997 := rfl
  have hBridge8 : (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogY) = N3.frac (117058825411119876858025) (3448020603394481192100009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082E2LogY ^ 2) = (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogY) := pow_two q11EdgeS001G021082E2LogY
  have hBridge10 : (q11EdgeS001G021082E2LogY ^ 2) = N3.frac (117058825411119876858025) (3448020603394481192100009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3448020603394481192100009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3448020603394481192100009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (117058825411119876858025 : Int) * (3448020603394481192100009 : Int) = (117058825411119876858025 : Int) * 1 * 3448020603394481192100009 := rfl
  have hBridge15 : (q11EdgeS001G021082E2LogP0 * (q11EdgeS001G021082E2LogY ^ 2)) = N3.frac (117058825411119876858025) (3448020603394481192100009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3448020603394481192100009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3448020603394481192100009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (117058825411119876858025 : Int) * 3448020603394481192100009 = (117058825411119876858025 : Int) * 3448020603394481192100009 := rfl
  have hBridge19 : (q11EdgeS001G021082E2LogP0 * (q11EdgeS001G021082E2LogY ^ 2)) = q11EdgeS001G021082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082E2LogY ^ 2) 0 q11EdgeS001G021082E2LogP0 q11EdgeS001G021082E2LogP1 q11EdgeS001G021082E2LogP0_exact hBridge19
theorem q11EdgeS001G021082E2LogP2_exact : (q11EdgeS001G021082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G021082E2LogP2 := by
  have hBridge1 : q11EdgeS001G021082E2LogP2 = N3.frac (13702768606631044607309749789007639946006900625) (11888846081432842164869279147891498203071457800081) := rfl
  have hBridge2 : q11EdgeS001G021082E2LogP1 = N3.frac (117058825411119876858025) (3448020603394481192100009) := rfl
  have hBridge3 : q11EdgeS001G021082E2LogY = N3.frac (-342138605555) (1856884649997) := rfl
  have hInt4 : (1856884649997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1856884649997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3448020603394481192100009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-342138605555 : Int) * (-342138605555 : Int) * (3448020603394481192100009 : Int) = (117058825411119876858025 : Int) * 1856884649997 * 1856884649997 := rfl
  have hBridge8 : (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogY) = N3.frac (117058825411119876858025) (3448020603394481192100009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082E2LogY ^ 2) = (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogY) := pow_two q11EdgeS001G021082E2LogY
  have hBridge10 : (q11EdgeS001G021082E2LogY ^ 2) = N3.frac (117058825411119876858025) (3448020603394481192100009) := hBridge9.trans hBridge8
  have hInt11 : (3448020603394481192100009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3448020603394481192100009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11888846081432842164869279147891498203071457800081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117058825411119876858025 : Int) * (117058825411119876858025 : Int) * (11888846081432842164869279147891498203071457800081 : Int) = (13702768606631044607309749789007639946006900625 : Int) * 3448020603394481192100009 * 3448020603394481192100009 := rfl
  have hBridge15 : (q11EdgeS001G021082E2LogP1 * (q11EdgeS001G021082E2LogY ^ 2)) = N3.frac (13702768606631044607309749789007639946006900625) (11888846081432842164869279147891498203071457800081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11888846081432842164869279147891498203071457800081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11888846081432842164869279147891498203071457800081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13702768606631044607309749789007639946006900625 : Int) * 11888846081432842164869279147891498203071457800081 = (13702768606631044607309749789007639946006900625 : Int) * 11888846081432842164869279147891498203071457800081 := rfl
  have hBridge19 : (q11EdgeS001G021082E2LogP1 * (q11EdgeS001G021082E2LogY ^ 2)) = q11EdgeS001G021082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082E2LogY ^ 2) 1 q11EdgeS001G021082E2LogP1 q11EdgeS001G021082E2LogP2 q11EdgeS001G021082E2LogP1_exact hBridge19
theorem q11EdgeS001G021082E2LogP3_exact : (q11EdgeS001G021082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G021082E2LogP3 := by
  have hBridge1 : q11EdgeS001G021082E2LogP3 = N3.frac (1604029997972597832426431591757487324137426389422549569766893408765625) (40992986239366181720213545556591680687235258612039310646787623999680300729) := rfl
  have hBridge2 : q11EdgeS001G021082E2LogP2 = N3.frac (13702768606631044607309749789007639946006900625) (11888846081432842164869279147891498203071457800081) := rfl
  have hBridge3 : q11EdgeS001G021082E2LogY = N3.frac (-342138605555) (1856884649997) := rfl
  have hInt4 : (1856884649997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1856884649997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3448020603394481192100009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-342138605555 : Int) * (-342138605555 : Int) * (3448020603394481192100009 : Int) = (117058825411119876858025 : Int) * 1856884649997 * 1856884649997 := rfl
  have hBridge8 : (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogY) = N3.frac (117058825411119876858025) (3448020603394481192100009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082E2LogY ^ 2) = (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogY) := pow_two q11EdgeS001G021082E2LogY
  have hBridge10 : (q11EdgeS001G021082E2LogY ^ 2) = N3.frac (117058825411119876858025) (3448020603394481192100009) := hBridge9.trans hBridge8
  have hInt11 : (11888846081432842164869279147891498203071457800081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3448020603394481192100009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40992986239366181720213545556591680687235258612039310646787623999680300729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13702768606631044607309749789007639946006900625 : Int) * (117058825411119876858025 : Int) * (40992986239366181720213545556591680687235258612039310646787623999680300729 : Int) = (1604029997972597832426431591757487324137426389422549569766893408765625 : Int) * 11888846081432842164869279147891498203071457800081 * 3448020603394481192100009 := rfl
  have hBridge15 : (q11EdgeS001G021082E2LogP2 * (q11EdgeS001G021082E2LogY ^ 2)) = N3.frac (1604029997972597832426431591757487324137426389422549569766893408765625) (40992986239366181720213545556591680687235258612039310646787623999680300729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40992986239366181720213545556591680687235258612039310646787623999680300729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40992986239366181720213545556591680687235258612039310646787623999680300729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1604029997972597832426431591757487324137426389422549569766893408765625 : Int) * 40992986239366181720213545556591680687235258612039310646787623999680300729 = (1604029997972597832426431591757487324137426389422549569766893408765625 : Int) * 40992986239366181720213545556591680687235258612039310646787623999680300729 := rfl
  have hBridge19 : (q11EdgeS001G021082E2LogP2 * (q11EdgeS001G021082E2LogY ^ 2)) = q11EdgeS001G021082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082E2LogY ^ 2) 2 q11EdgeS001G021082E2LogP2 q11EdgeS001G021082E2LogP3 q11EdgeS001G021082E2LogP2_exact hBridge19
theorem q11EdgeS001G021082E2LogP4_exact : (q11EdgeS001G021082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G021082E2LogP4 := by
  have hBridge1 : q11EdgeS001G021082E2LogP4 = N3.frac (187765867486873299704457492349472741409431048958464686612709634841050424606804780118625390625) (141344661148001046312182722889098439881351796934697848351596227109649454631544195726078416163606561) := rfl
  have hBridge2 : q11EdgeS001G021082E2LogP3 = N3.frac (1604029997972597832426431591757487324137426389422549569766893408765625) (40992986239366181720213545556591680687235258612039310646787623999680300729) := rfl
  have hBridge3 : q11EdgeS001G021082E2LogY = N3.frac (-342138605555) (1856884649997) := rfl
  have hInt4 : (1856884649997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1856884649997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3448020603394481192100009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-342138605555 : Int) * (-342138605555 : Int) * (3448020603394481192100009 : Int) = (117058825411119876858025 : Int) * 1856884649997 * 1856884649997 := rfl
  have hBridge8 : (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogY) = N3.frac (117058825411119876858025) (3448020603394481192100009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082E2LogY ^ 2) = (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogY) := pow_two q11EdgeS001G021082E2LogY
  have hBridge10 : (q11EdgeS001G021082E2LogY ^ 2) = N3.frac (117058825411119876858025) (3448020603394481192100009) := hBridge9.trans hBridge8
  have hInt11 : (40992986239366181720213545556591680687235258612039310646787623999680300729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3448020603394481192100009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (141344661148001046312182722889098439881351796934697848351596227109649454631544195726078416163606561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1604029997972597832426431591757487324137426389422549569766893408765625 : Int) * (117058825411119876858025 : Int) * (141344661148001046312182722889098439881351796934697848351596227109649454631544195726078416163606561 : Int) = (187765867486873299704457492349472741409431048958464686612709634841050424606804780118625390625 : Int) * 40992986239366181720213545556591680687235258612039310646787623999680300729 * 3448020603394481192100009 := rfl
  have hBridge15 : (q11EdgeS001G021082E2LogP3 * (q11EdgeS001G021082E2LogY ^ 2)) = N3.frac (187765867486873299704457492349472741409431048958464686612709634841050424606804780118625390625) (141344661148001046312182722889098439881351796934697848351596227109649454631544195726078416163606561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (141344661148001046312182722889098439881351796934697848351596227109649454631544195726078416163606561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (141344661148001046312182722889098439881351796934697848351596227109649454631544195726078416163606561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (187765867486873299704457492349472741409431048958464686612709634841050424606804780118625390625 : Int) * 141344661148001046312182722889098439881351796934697848351596227109649454631544195726078416163606561 = (187765867486873299704457492349472741409431048958464686612709634841050424606804780118625390625 : Int) * 141344661148001046312182722889098439881351796934697848351596227109649454631544195726078416163606561 := rfl
  have hBridge19 : (q11EdgeS001G021082E2LogP3 * (q11EdgeS001G021082E2LogY ^ 2)) = q11EdgeS001G021082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082E2LogY ^ 2) 3 q11EdgeS001G021082E2LogP3 q11EdgeS001G021082E2LogP4 q11EdgeS001G021082E2LogP3_exact hBridge19
theorem q11EdgeS001G021082E2LogP5_exact : (q11EdgeS001G021082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G021082E2LogP5 := by
  have hBridge1 : q11EdgeS001G021082E2LogP5 = N3.frac (21979651900313371706620232369507632359820164496377057045058026813855132300951769273658869373558722970485113291015625) (487359303818119050376598477805478586093790189625062267996309044248353571565990179210793330764674463678037242524406840559049) := rfl
  have hBridge2 : q11EdgeS001G021082E2LogP4 = N3.frac (187765867486873299704457492349472741409431048958464686612709634841050424606804780118625390625) (141344661148001046312182722889098439881351796934697848351596227109649454631544195726078416163606561) := rfl
  have hBridge3 : q11EdgeS001G021082E2LogY = N3.frac (-342138605555) (1856884649997) := rfl
  have hInt4 : (1856884649997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1856884649997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3448020603394481192100009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-342138605555 : Int) * (-342138605555 : Int) * (3448020603394481192100009 : Int) = (117058825411119876858025 : Int) * 1856884649997 * 1856884649997 := rfl
  have hBridge8 : (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogY) = N3.frac (117058825411119876858025) (3448020603394481192100009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082E2LogY ^ 2) = (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogY) := pow_two q11EdgeS001G021082E2LogY
  have hBridge10 : (q11EdgeS001G021082E2LogY ^ 2) = N3.frac (117058825411119876858025) (3448020603394481192100009) := hBridge9.trans hBridge8
  have hInt11 : (141344661148001046312182722889098439881351796934697848351596227109649454631544195726078416163606561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3448020603394481192100009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (487359303818119050376598477805478586093790189625062267996309044248353571565990179210793330764674463678037242524406840559049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (187765867486873299704457492349472741409431048958464686612709634841050424606804780118625390625 : Int) * (117058825411119876858025 : Int) * (487359303818119050376598477805478586093790189625062267996309044248353571565990179210793330764674463678037242524406840559049 : Int) = (21979651900313371706620232369507632359820164496377057045058026813855132300951769273658869373558722970485113291015625 : Int) * 141344661148001046312182722889098439881351796934697848351596227109649454631544195726078416163606561 * 3448020603394481192100009 := rfl
  have hBridge15 : (q11EdgeS001G021082E2LogP4 * (q11EdgeS001G021082E2LogY ^ 2)) = N3.frac (21979651900313371706620232369507632359820164496377057045058026813855132300951769273658869373558722970485113291015625) (487359303818119050376598477805478586093790189625062267996309044248353571565990179210793330764674463678037242524406840559049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (487359303818119050376598477805478586093790189625062267996309044248353571565990179210793330764674463678037242524406840559049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (487359303818119050376598477805478586093790189625062267996309044248353571565990179210793330764674463678037242524406840559049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21979651900313371706620232369507632359820164496377057045058026813855132300951769273658869373558722970485113291015625 : Int) * 487359303818119050376598477805478586093790189625062267996309044248353571565990179210793330764674463678037242524406840559049 = (21979651900313371706620232369507632359820164496377057045058026813855132300951769273658869373558722970485113291015625 : Int) * 487359303818119050376598477805478586093790189625062267996309044248353571565990179210793330764674463678037242524406840559049 := rfl
  have hBridge19 : (q11EdgeS001G021082E2LogP4 * (q11EdgeS001G021082E2LogY ^ 2)) = q11EdgeS001G021082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082E2LogY ^ 2) 4 q11EdgeS001G021082E2LogP4 q11EdgeS001G021082E2LogP5 q11EdgeS001G021082E2LogP4_exact hBridge19
theorem q11EdgeS001G021082E2LogP6_exact : (q11EdgeS001G021082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G021082E2LogP6 := by
  have hBridge1 : q11EdgeS001G021082E2LogP6 = N3.frac (2572912234395972206404297681335528341988514542922254720237299459261482274971671023334546657988656453614308302430086831939409995586181640625) (1680424920820865129556508531337743275665901838126092630927035572151182059323683244169520389345701779568238854965579680691134916230857999623877931441) := rfl
  have hBridge2 : q11EdgeS001G021082E2LogP5 = N3.frac (21979651900313371706620232369507632359820164496377057045058026813855132300951769273658869373558722970485113291015625) (487359303818119050376598477805478586093790189625062267996309044248353571565990179210793330764674463678037242524406840559049) := rfl
  have hBridge3 : q11EdgeS001G021082E2LogY = N3.frac (-342138605555) (1856884649997) := rfl
  have hInt4 : (1856884649997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1856884649997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3448020603394481192100009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-342138605555 : Int) * (-342138605555 : Int) * (3448020603394481192100009 : Int) = (117058825411119876858025 : Int) * 1856884649997 * 1856884649997 := rfl
  have hBridge8 : (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogY) = N3.frac (117058825411119876858025) (3448020603394481192100009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082E2LogY ^ 2) = (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogY) := pow_two q11EdgeS001G021082E2LogY
  have hBridge10 : (q11EdgeS001G021082E2LogY ^ 2) = N3.frac (117058825411119876858025) (3448020603394481192100009) := hBridge9.trans hBridge8
  have hInt11 : (487359303818119050376598477805478586093790189625062267996309044248353571565990179210793330764674463678037242524406840559049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3448020603394481192100009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1680424920820865129556508531337743275665901838126092630927035572151182059323683244169520389345701779568238854965579680691134916230857999623877931441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21979651900313371706620232369507632359820164496377057045058026813855132300951769273658869373558722970485113291015625 : Int) * (117058825411119876858025 : Int) * (1680424920820865129556508531337743275665901838126092630927035572151182059323683244169520389345701779568238854965579680691134916230857999623877931441 : Int) = (2572912234395972206404297681335528341988514542922254720237299459261482274971671023334546657988656453614308302430086831939409995586181640625 : Int) * 487359303818119050376598477805478586093790189625062267996309044248353571565990179210793330764674463678037242524406840559049 * 3448020603394481192100009 := rfl
  have hBridge15 : (q11EdgeS001G021082E2LogP5 * (q11EdgeS001G021082E2LogY ^ 2)) = N3.frac (2572912234395972206404297681335528341988514542922254720237299459261482274971671023334546657988656453614308302430086831939409995586181640625) (1680424920820865129556508531337743275665901838126092630927035572151182059323683244169520389345701779568238854965579680691134916230857999623877931441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1680424920820865129556508531337743275665901838126092630927035572151182059323683244169520389345701779568238854965579680691134916230857999623877931441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1680424920820865129556508531337743275665901838126092630927035572151182059323683244169520389345701779568238854965579680691134916230857999623877931441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2572912234395972206404297681335528341988514542922254720237299459261482274971671023334546657988656453614308302430086831939409995586181640625 : Int) * 1680424920820865129556508531337743275665901838126092630927035572151182059323683244169520389345701779568238854965579680691134916230857999623877931441 = (2572912234395972206404297681335528341988514542922254720237299459261482274971671023334546657988656453614308302430086831939409995586181640625 : Int) * 1680424920820865129556508531337743275665901838126092630927035572151182059323683244169520389345701779568238854965579680691134916230857999623877931441 := rfl
  have hBridge19 : (q11EdgeS001G021082E2LogP5 * (q11EdgeS001G021082E2LogY ^ 2)) = q11EdgeS001G021082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082E2LogY ^ 2) 5 q11EdgeS001G021082E2LogP5 q11EdgeS001G021082E2LogP6 q11EdgeS001G021082E2LogP5_exact hBridge19
def q11EdgeS001G021082E2LogPositive : QI := ⟨((-1934106760359 : Rat) / 1099511627776), ((-60440836221 : Rat) / 34359738368)⟩
theorem q11EdgeS001G021082E2LogPositive_exact : logPos q11EdgeS001G021082E2LogArgument q11EdgeS001G021082E2LogK = q11EdgeS001G021082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G021082E2LogArgument q11EdgeS001G021082E2LogK q11EdgeS001G021082E2LogDown q11EdgeS001G021082E2LogUp q11EdgeS001G021082E2LogY q11EdgeS001G021082E2LogH0 q11EdgeS001G021082E2LogP6 q11EdgeS001G021082E2LogPositive
    q11EdgeS001G021082E2LogDown_exact q11EdgeS001G021082E2LogUp_exact q11EdgeS001G021082E2LogY_exact q11EdgeS001G021082E2LogH0_exact q11EdgeS001G021082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082E2LogDown = N3.frac (757373022221) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G021082E2LogUp = N3.frac (378686511111) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G021082E2LogY = N3.frac (-342138605555) (1856884649997) := rfl
  have hBridge7 : q11EdgeS001G021082E2LogH0 = N3.frac (1405933471578979162202820629547390150992035544286538823413983925085411269139503094644744841811581808291586697369712344278324) (1389876533110932106629558621889698189971179429671473875396881348411971296688194214786336535884441989007735839791826915668399) := rfl
  have hBridge8 : q11EdgeS001G021082E2LogP6 = N3.frac (2572912234395972206404297681335528341988514542922254720237299459261482274971671023334546657988656453614308302430086831939409995586181640625) (1680424920820865129556508531337743275665901838126092630927035572151182059323683244169520389345701779568238854965579680691134916230857999623877931441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (757373022221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 757373022220 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G021082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1856884649997 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1856884649996 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-342138605555 : Int) * 1 < (0 : Int) * 1856884649997 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 342138605554 rfl
  have hBridge16 : q11EdgeS001G021082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G021082E2LogY) = N3.frac (342138605555) (1856884649997) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-342138605555) (1856884649997))
  have hInt18 : (1856884649997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1389876533110932106629558621889698189971179429671473875396881348411971296688194214786336535884441989007735839791826915668399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2580840399724736946393257844942245886224597930782800843811467212111300733015667759765486760573635493596280086197279387642119112428344803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-342138605555 : Int) * (1405933471578979162202820629547390150992035544286538823413983925085411269139503094644744841811581808291586697369712344278324 : Int) * (2580840399724736946393257844942245886224597930782800843811467212111300733015667759765486760573635493596280086197279387642119112428344803 : Int) = (-481024117469132154606475212281131297049955941033191840400230844615908195897072393567360188286193659937688809476461167762855856172489820 : Int) * 1856884649997 * 1389876533110932106629558621889698189971179429671473875396881348411971296688194214786336535884441989007735839791826915668399 := rfl
  have hBridge22 : (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogH0) = N3.frac (-481024117469132154606475212281131297049955941033191840400230844615908195897072393567360188286193659937688809476461167762855856172489820) (2580840399724736946393257844942245886224597930782800843811467212111300733015667759765486760573635493596280086197279387642119112428344803) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2580840399724736946393257844942245886224597930782800843811467212111300733015667759765486760573635493596280086197279387642119112428344803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2580840399724736946393257844942245886224597930782800843811467212111300733015667759765486760573635493596280086197279387642119112428344803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-481024117469132154606475212281131297049955941033191840400230844615908195897072393567360188286193659937688809476461167762855856172489820 : Int) * (2580840399724736946393257844942245886224597930782800843811467212111300733015667759765486760573635493596280086197279387642119112428344803 : Int) = (-962048234938264309212950424562262594099911882066383680800461689231816391794144787134720376572387319875377618952922335525711712344979640 : Int) * 1 * 2580840399724736946393257844942245886224597930782800843811467212111300733015667759765486760573635493596280086197279387642119112428344803 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogH0)) = N3.frac (-962048234938264309212950424562262594099911882066383680800461689231816391794144787134720376572387319875377618952922335525711712344979640) (2580840399724736946393257844942245886224597930782800843811467212111300733015667759765486760573635493596280086197279387642119112428344803) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1856884649997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1680424920820865129556508531337743275665901838126092630927035572151182059323683244169520389345701779568238854965579680691134916230857999623877931441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3120355240944688584031279404046429928630718421796128465332149346038716338597083251382613359105548616789909251980456470862373077986042671082592130367673646855677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (342138605555 : Int) * (2572912234395972206404297681335528341988514542922254720237299459261482274971671023334546657988656453614308302430086831939409995586181640625 : Int) * (3120355240944688584031279404046429928630718421796128465332149346038716338597083251382613359105548616789909251980456470862373077986042671082592130367673646855677 : Int) = (880292604091637238407703049251257417007131521541258424758506275690679075681156601051881659822324420047550982389289126557317372139284891350379638671875 : Int) * 1856884649997 * 1680424920820865129556508531337743275665901838126092630927035572151182059323683244169520389345701779568238854965579680691134916230857999623877931441 := rfl
  have hBridge32 : ((-q11EdgeS001G021082E2LogY) * q11EdgeS001G021082E2LogP6) = N3.frac (880292604091637238407703049251257417007131521541258424758506275690679075681156601051881659822324420047550982389289126557317372139284891350379638671875) (3120355240944688584031279404046429928630718421796128465332149346038716338597083251382613359105548616789909251980456470862373077986042671082592130367673646855677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1856884649997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1856884649997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3448020603394481192100009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-342138605555 : Int) * (-342138605555 : Int) * (3448020603394481192100009 : Int) = (117058825411119876858025 : Int) * 1856884649997 * 1856884649997 := rfl
  have hBridge37 : (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogY) = N3.frac (117058825411119876858025) (3448020603394481192100009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G021082E2LogY ^ 2) = (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogY) := pow_two q11EdgeS001G021082E2LogY
  have hBridge39 : (q11EdgeS001G021082E2LogY ^ 2) = N3.frac (117058825411119876858025) (3448020603394481192100009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3448020603394481192100009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3448020603394481192100009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3448020603394481192100009 - (117058825411119876858025 : Int) * 1) * (3448020603394481192100009 : Int) = (3330961777983361315241984 : Int) * 1 * 3448020603394481192100009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G021082E2LogY ^ 2)) = N3.frac (3330961777983361315241984) (3448020603394481192100009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3120355240944688584031279404046429928630718421796128465332149346038716338597083251382613359105548616789909251980456470862373077986042671082592130367673646855677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3448020603394481192100009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3014420514507490453148082250611594855463602505808267556369792569065260058651000578798667075061703206686148658812029495255162383308276992505322048291436706660352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3330961777983361315241984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (880292604091637238407703049251257417007131521541258424758506275690679075681156601051881659822324420047550982389289126557317372139284891350379638671875 : Int) * 3448020603394481192100009 * (3014420514507490453148082250611594855463602505808267556369792569065260058651000578798667075061703206686148658812029495255162383308276992505322048291436706660352 : Int) = (880292604091637238407703049251257417007131521541258424758506275690679075681156601051881659822324420047550982389289126557317372139284891350379638671875 : Int) * 3120355240944688584031279404046429928630718421796128465332149346038716338597083251382613359105548616789909251980456470862373077986042671082592130367673646855677 * (3330961777983361315241984 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G021082E2LogY) * q11EdgeS001G021082E2LogP6) / ((1 : Rat) - (q11EdgeS001G021082E2LogY ^ 2))) = N3.frac (880292604091637238407703049251257417007131521541258424758506275690679075681156601051881659822324420047550982389289126557317372139284891350379638671875) (3014420514507490453148082250611594855463602505808267556369792569065260058651000578798667075061703206686148658812029495255162383308276992505322048291436706660352) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3014420514507490453148082250611594855463602505808267556369792569065260058651000578798667075061703206686148658812029495255162383308276992505322048291436706660352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1507210257253745226574041125305797427731801252904133778184896284532630029325500289399333537530851603343074329406014747627581191654138496252661024145718353330176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (880292604091637238407703049251257417007131521541258424758506275690679075681156601051881659822324420047550982389289126557317372139284891350379638671875 : Int) * (1507210257253745226574041125305797427731801252904133778184896284532630029325500289399333537530851603343074329406014747627581191654138496252661024145718353330176 : Int) = (880292604091637238407703049251257417007131521541258424758506275690679075681156601051881659822324420047550982389289126557317372139284891350379638671875 : Int) * 1 * 3014420514507490453148082250611594855463602505808267556369792569065260058651000578798667075061703206686148658812029495255162383308276992505322048291436706660352 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G021082E2LogY) * q11EdgeS001G021082E2LogP6) / ((1 : Rat) - (q11EdgeS001G021082E2LogY ^ 2)))) = N3.frac (880292604091637238407703049251257417007131521541258424758506275690679075681156601051881659822324420047550982389289126557317372139284891350379638671875) (1507210257253745226574041125305797427731801252904133778184896284532630029325500289399333537530851603343074329406014747627581191654138496252661024145718353330176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G021082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G021082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G021082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G021082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((378686511111 : Int) * 1099511627776 - (757373022221 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G021082E2LogUp - q11EdgeS001G021082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (757373022221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (757373022221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (757373022221 : Int) = (1 : Int) * 1099511627776 * (757373022221 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G021082E2LogUp - q11EdgeS001G021082E2LogDown) / q11EdgeS001G021082E2LogDown) = N3.frac (1) (757373022221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2580840399724736946393257844942245886224597930782800843811467212111300733015667759765486760573635493596280086197279387642119112428344803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1507210257253745226574041125305797427731801252904133778184896284532630029325500289399333537530851603343074329406014747627581191654138496252661024145718353330176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (116055189808538382446201166648546401935348696473618300920237013909012512258063522283748682389875573457416723364263135567323751757368664211454898859220313206423552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-962048234938264309212950424562262594099911882066383680800461689231816391794144787134720376572387319875377618952922335525711712344979640 : Int) * 1507210257253745226574041125305797427731801252904133778184896284532630029325500289399333537530851603343074329406014747627581191654138496252661024145718353330176 - (880292604091637238407703049251257417007131521541258424758506275690679075681156601051881659822324420047550982389289126557317372139284891350379638671875 : Int) * 2580840399724736946393257844942245886224597930782800843811467212111300733015667759765486760573635493596280086197279387642119112428344803) * (116055189808538382446201166648546401935348696473618300920237013909012512258063522283748682389875573457416723364263135567323751757368664211454898859220313206423552 : Int) = (-43261369706384688230737430397781132353953605218201195100674698673961286935641730376952333100804370286020379450750407835688227208686988703679659342401873246012135 : Int) * 2580840399724736946393257844942245886224597930782800843811467212111300733015667759765486760573635493596280086197279387642119112428344803 * 1507210257253745226574041125305797427731801252904133778184896284532630029325500289399333537530851603343074329406014747627581191654138496252661024145718353330176 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082E2LogY) * q11EdgeS001G021082E2LogP6) / ((1 : Rat) - (q11EdgeS001G021082E2LogY ^ 2))))) = N3.frac (-43261369706384688230737430397781132353953605218201195100674698673961286935641730376952333100804370286020379450750407835688227208686988703679659342401873246012135) (116055189808538382446201166648546401935348696473618300920237013909012512258063522283748682389875573457416723364263135567323751757368664211454898859220313206423552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G021082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (116055189808538382446201166648546401935348696473618300920237013909012512258063522283748682389875573457416723364263135567323751757368664211454898859220313206423552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (55339426903027716849423011135361863105463360058602476558798319773203140381843339101671544260919367531498300249225204261457324865993816476561974935159832576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-43261369706384688230737430397781132353953605218201195100674698673961286935641730376952333100804370286020379450750407835688227208686988703679659342401873246012135 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 116055189808538382446201166648546401935348696473618300920237013909012512258063522283748682389875573457416723364263135567323751757368664211454898859220313206423552) * (55339426903027716849423011135361863105463360058602476558798319773203140381843339101671544260919367531498300249225204261457324865993816476561974935159832576000000000000000000000 : Int) = (-97345364054040930744763660727699172759345236757359015568002896730845443549529465480326292446453755750322463321960167241537383700179679220521101432833833734925579028115336923411 : Int) * 116055189808538382446201166648546401935348696473618300920237013909012512258063522283748682389875573457416723364263135567323751757368664211454898859220313206423552 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082E2LogY) * q11EdgeS001G021082E2LogP6) / ((1 : Rat) - (q11EdgeS001G021082E2LogY ^ 2))))) + ((q11EdgeS001G021082E2LogK : Rat) * L2.hi)) = N3.frac (-97345364054040930744763660727699172759345236757359015568002896730845443549529465480326292446453755750322463321960167241537383700179679220521101432833833734925579028115336923411) (55339426903027716849423011135361863105463360058602476558798319773203140381843339101671544260919367531498300249225204261457324865993816476561974935159832576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2580840399724736946393257844942245886224597930782800843811467212111300733015667759765486760573635493596280086197279387642119112428344803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1507210257253745226574041125305797427731801252904133778184896284532630029325500289399333537530851603343074329406014747627581191654138496252661024145718353330176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (116055189808538382446201166648546401935348696473618300920237013909012512258063522283748682389875573457416723364263135567323751757368664211454898859220313206423552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-962048234938264309212950424562262594099911882066383680800461689231816391794144787134720376572387319875377618952922335525711712344979640 : Int) * 1507210257253745226574041125305797427731801252904133778184896284532630029325500289399333537530851603343074329406014747627581191654138496252661024145718353330176 + (880292604091637238407703049251257417007131521541258424758506275690679075681156601051881659822324420047550982389289126557317372139284891350379638671875 : Int) * 2580840399724736946393257844942245886224597930782800843811467212111300733015667759765486760573635493596280086197279387642119112428344803) * (116055189808538382446201166648546401935348696473618300920237013909012512258063522283748682389875573457416723364263135567323751757368664211454898859220313206423552 : Int) = (-43261369570819627200625295682994862769259962999102940783320901261151320479277152722054216538814594673382418763427556547737701718860113394229786074443408890543385 : Int) * 2580840399724736946393257844942245886224597930782800843811467212111300733015667759765486760573635493596280086197279387642119112428344803 * 1507210257253745226574041125305797427731801252904133778184896284532630029325500289399333537530851603343074329406014747627581191654138496252661024145718353330176 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082E2LogY) * q11EdgeS001G021082E2LogP6) / ((1 : Rat) - (q11EdgeS001G021082E2LogY ^ 2))))) = N3.frac (-43261369570819627200625295682994862769259962999102940783320901261151320479277152722054216538814594673382418763427556547737701718860113394229786074443408890543385) (116055189808538382446201166648546401935348696473618300920237013909012512258063522283748682389875573457416723364263135567323751757368664211454898859220313206423552) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (116055189808538382446201166648546401935348696473618300920237013909012512258063522283748682389875573457416723364263135567323751757368664211454898859220313206423552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (757373022221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (116055189808538382446201166648546401935348696473618300920237013909012512258063522283748682389875573457416723364263135567323751757368664211454898859220313206423552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-43261369570819627200625295682994862769259962999102940783320901261151320479277152722054216538814594673382418763427556547737701718860113394229786074443408890543385 : Int) * 757373022221 + (1 : Int) * 116055189808538382446201166648546401935348696473618300920237013909012512258063522283748682389875573457416723364263135567323751757368664211454898859220313206423552) * (116055189808538382446201166648546401935348696473618300920237013909012512258063522283748682389875573457416723364263135567323751757368664211454898859220313206423552 : Int) = (-43261369570666393343062999649792700805652459947617050225556570849532407556153211879799509721246621575302680825809553250083029769394185294502200908131981207944473 : Int) * 116055189808538382446201166648546401935348696473618300920237013909012512258063522283748682389875573457416723364263135567323751757368664211454898859220313206423552 * 757373022221 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082E2LogY) * q11EdgeS001G021082E2LogP6) / ((1 : Rat) - (q11EdgeS001G021082E2LogY ^ 2))))) + ((q11EdgeS001G021082E2LogUp - q11EdgeS001G021082E2LogDown) / q11EdgeS001G021082E2LogDown)) = N3.frac (-43261369570666393343062999649792700805652459947617050225556570849532407556153211879799509721246621575302680825809553250083029769394185294502200908131981207944473) (116055189808538382446201166648546401935348696473618300920237013909012512258063522283748682389875573457416723364263135567323751757368664211454898859220313206423552) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G021082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (116055189808538382446201166648546401935348696473618300920237013909012512258063522283748682389875573457416723364263135567323751757368664211454898859220313206423552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (55339426903027716849423011135361863105463360058602476558798319773203140381843339101671544260919367531498300249225204261457324865993816476561974935159832576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-43261369570666393343062999649792700805652459947617050225556570849532407556153211879799509721246621575302680825809553250083029769394185294502200908131981207944473 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 116055189808538382446201166648546401935348696473618300920237013909012512258063522283748682389875573457416723364263135567323751757368664211454898859220313206423552) * (55339426903027716849423011135361863105463360058602476558798319773203140381843339101671544260919367531498300249225204261457324865993816476561974935159832576000000000000000000000 : Int) = (-97345363989325404694240598437695630663591782737869137066592972596888479065634644063008497453971629631049660973956490954592025954998915174656945693152289733112371498227927414509 : Int) * 116055189808538382446201166648546401935348696473618300920237013909012512258063522283748682389875573457416723364263135567323751757368664211454898859220313206423552 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082E2LogY) * q11EdgeS001G021082E2LogP6) / ((1 : Rat) - (q11EdgeS001G021082E2LogY ^ 2))))) + ((q11EdgeS001G021082E2LogUp - q11EdgeS001G021082E2LogDown) / q11EdgeS001G021082E2LogDown)) + ((q11EdgeS001G021082E2LogK : Rat) * L2.lo)) = N3.frac (-97345363989325404694240598437695630663591782737869137066592972596888479065634644063008497453971629631049660973956490954592025954998915174656945693152289733112371498227927414509) (55339426903027716849423011135361863105463360058602476558798319773203140381843339101671544260919367531498300249225204261457324865993816476561974935159832576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (55339426903027716849423011135361863105463360058602476558798319773203140381843339101671544260919367531498300249225204261457324865993816476561974935159832576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1934106760359 : Int) * 55339426903027716849423011135361863105463360058602476558798319773203140381843339101671544260919367531498300249225204261457324865993816476561974935159832576000000000000000000000 ≤ (-97345364054040930744763660727699172759345236757359015568002896730845443549529465480326292446453755750322463321960167241537383700179679220521101432833833734925579028115336923411 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32763690316721690276393344189867693482473172147866628587354878516248945448256280772054643519656500317562263161307291757065148976998296757408405017628555361577829869695547736064 rfl
  have hInt115 : (-97345364054040930744763660727699172759345236757359015568002896730845443549529465480326292446453755750322463321960167241537383700179679220521101432833833734925579028115336923411 : Int) * 1099511627776 < ((-1934106760359 : Int)+1) * 55339426903027716849423011135361863105463360058602476558798319773203140381843339101671544260919367531498300249225204261457324865993816476561974935159832576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22575736586306026573029666945494169622990187910735847971443441256954194933587058329616900741262867213936037087917912504392175888995519719153569917531277214422170130304452263935 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082E2LogY) * q11EdgeS001G021082E2LogP6) / ((1 : Rat) - (q11EdgeS001G021082E2LogY ^ 2))))) + ((q11EdgeS001G021082E2LogK : Rat) * L2.hi))) = N3.frac (-1934106760359) 1099511627776 := root129_rdn_cert (-1934106760359 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (55339426903027716849423011135361863105463360058602476558798319773203140381843339101671544260919367531498300249225204261457324865993816476561974935159832576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1934106759072 : Int)-1) * 55339426903027716849423011135361863105463360058602476558798319773203140381843339101671544260919367531498300249225204261457324865993816476561974935159832576000000000000000000000 < (-97345363989325404694240598437695630663591782737869137066592972596888479065634644063008497453971629631049660973956490954592025954998915174656945693152289733112371498227927414509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21734083213822456628437766622130426000278477026774969540404745796025247329638364097532895964314689869385080949156564693296266740423705807936399700692769307783629010434330198015 rfl
  have hInt119 : (-97345363989325404694240598437695630663591782737869137066592972596888479065634644063008497453971629631049660973956490954592025954998915174656945693152289733112371498227927414509 : Int) * 1099511627776 ≤ (-1934106759072 : Int) * 55339426903027716849423011135361863105463360058602476558798319773203140381843339101671544260919367531498300249225204261457324865993816476561974935159832576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33605343689205260220985244513231437105184883031827507018393573977177893052204975004138648296604677662113219300068639568161058125570110668625575234467063268216370989565669801984 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082E2LogY) * q11EdgeS001G021082E2LogP6) / ((1 : Rat) - (q11EdgeS001G021082E2LogY ^ 2))))) + ((q11EdgeS001G021082E2LogUp - q11EdgeS001G021082E2LogDown) / q11EdgeS001G021082E2LogDown)) + ((q11EdgeS001G021082E2LogK : Rat) * L2.lo))) = N3.frac (-1934106759072) 1099511627776 := root129_rup_cert (-1934106759072 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G021082E2LogPositive.lo = N3.frac (-1934106760359) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G021082E2LogPositive.hi = N3.frac (-60440836221) (34359738368) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1934106760359 : Int) * 1099511627776 = (-1934106760359 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082E2LogY) * q11EdgeS001G021082E2LogP6) / ((1 : Rat) - (q11EdgeS001G021082E2LogY ^ 2))))) + ((q11EdgeS001G021082E2LogK : Rat) * L2.hi))) = q11EdgeS001G021082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1934106759072 : Int) * 34359738368 = (-60440836221 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G021082E2LogY * q11EdgeS001G021082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082E2LogY) * q11EdgeS001G021082E2LogP6) / ((1 : Rat) - (q11EdgeS001G021082E2LogY ^ 2))))) + ((q11EdgeS001G021082E2LogUp - q11EdgeS001G021082E2LogDown) / q11EdgeS001G021082E2LogDown)) + ((q11EdgeS001G021082E2LogK : Rat) * L2.lo))) = q11EdgeS001G021082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G021082E2LogValue : QI := ⟨((-1934106760359 : Rat) / 1099511627776), ((-60440836221 : Rat) / 34359738368)⟩
theorem q11EdgeS001G021082E2LogValue_exact : logI q11EdgeS001G021082E2LogArgument = q11EdgeS001G021082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G021082E2LogArgument q11EdgeS001G021082E2LogK q11EdgeS001G021082E2LogPositive q11EdgeS001G021082E2LogValue q11EdgeS001G021082E2LogK_exact q11EdgeS001G021082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082E2LogArgument = N3.frac (11070400053554947839807850165390938481) (64285540814811894020098475862025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64285540814811894020098475862025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64285540814811894020098475862024999999 rfl
  have hInt7 : (0 : Int) * 64285540814811894020098475862025000000 < (11070400053554947839807850165390938481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11070400053554947839807850165390938480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G021082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G021082E2LogPositive.lo = N3.frac (-1934106760359) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G021082E2LogPositive.hi = N3.frac (-60440836221) (34359738368) := rfl
  have hBridge11 : q11EdgeS001G021082E2LogValue.lo = N3.frac (-1934106760359) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G021082E2LogValue.hi = N3.frac (-60440836221) (34359738368) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1934106760359 : Int) * 1099511627776 = (-1934106760359 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G021082E2LogPositive.lo = q11EdgeS001G021082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-60440836221 : Int) * 34359738368 = (-60440836221 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS001G021082E2LogPositive.hi = q11EdgeS001G021082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G021082E2AtanMagnitude : Rat := ((3212869589670892441 : Rat) / 864794226000000000)
def q11EdgeS001G021082E2AtanReduced : Rat := ((864794226000000000 : Rat) / 3212869589670892441)
def q11EdgeS001G021082E2AtanRatio : Rat := ((246307314329107559 : Rat) / 13716272584683569764)
def q11EdgeS001G021082E2AtanDown : Rat := ((19744267579 : Rat) / 1099511627776)
def q11EdgeS001G021082E2AtanUp : Rat := ((4936066895 : Rat) / 274877906944)
def q11EdgeS001G021082E2AtanIndex : Nat := 1
theorem q11EdgeS001G021082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G021082E2AtanArgument = q11EdgeS001G021082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G021082E2AtanArgument = N3.frac (3212869589670892441) (864794226000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (864794226000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864794225999999999 rfl
  have hInt5 : (0 : Int) * 864794226000000000 ≤ (3212869589670892441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3212869589670892441 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G021082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G021082E2AtanMagnitude = N3.frac (3212869589670892441) (864794226000000000) := rfl
  have hInt8 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3212869589670892441 : Int) * 864794226000000000 = (3212869589670892441 : Int) * 864794226000000000 := rfl
  have hBridge11 : q11EdgeS001G021082E2AtanArgument = q11EdgeS001G021082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G021082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G021082E2AtanMagnitude = q11EdgeS001G021082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G021082E2AtanMagnitude = N3.frac (3212869589670892441) (864794226000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (864794226000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864794225999999999 rfl
  have hInt5 : (1 : Int) * 864794226000000000 < (3212869589670892441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2348075363670892440 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G021082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3212869589670892441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3212869589670892441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 864794226000000000 * (3212869589670892441 : Int) = (864794226000000000 : Int) * 1 * (3212869589670892441 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G021082E2AtanMagnitude) = N3.frac (864794226000000000) (3212869589670892441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G021082E2AtanReduced = N3.frac (864794226000000000) (3212869589670892441) := rfl
  have hInt14 : (3212869589670892441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3212869589670892441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (864794226000000000 : Int) * 3212869589670892441 = (864794226000000000 : Int) * 3212869589670892441 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G021082E2AtanMagnitude) = q11EdgeS001G021082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G021082E2AtanIndex_exact : atIdx q11EdgeS001G021082E2AtanReduced = q11EdgeS001G021082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G021082E2AtanReduced = N3.frac (864794226000000000) (3212869589670892441) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3212869589670892441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3212869589670892440 rfl
  have hInt12 : (1 : Int) * 3212869589670892441 ≤ (864794226000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3705484218329107559 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G021082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3212869589670892441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3212869589670892440 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (864794226000000000 : Int) * 8 < (3 : Int) * 3212869589670892441 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2720254961012677322 rfl
  have hBridge25 : q11EdgeS001G021082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G021082E2AtanIndex]
theorem q11EdgeS001G021082E2AtanRatio_exact : (q11EdgeS001G021082E2AtanReduced - (q11EdgeS001G021082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G021082E2AtanReduced * ((q11EdgeS001G021082E2AtanIndex : Rat) / 4)) = q11EdgeS001G021082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G021082E2AtanReduced = N3.frac (864794226000000000) (3212869589670892441) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G021082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G021082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G021082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G021082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3212869589670892441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12851478358683569764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((864794226000000000 : Int) * 4 - (1 : Int) * 3212869589670892441) * (12851478358683569764 : Int) = (246307314329107559 : Int) * 3212869589670892441 * 4 := rfl
  have hBridge16 : (q11EdgeS001G021082E2AtanReduced - ((q11EdgeS001G021082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (246307314329107559) (12851478358683569764) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3212869589670892441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3212869589670892441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (864794226000000000 : Int) * (1 : Int) * (3212869589670892441 : Int) = (216198556500000000 : Int) * 3212869589670892441 * 4 := rfl
  have hBridge22 : (q11EdgeS001G021082E2AtanReduced * ((q11EdgeS001G021082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (216198556500000000) (3212869589670892441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3212869589670892441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3212869589670892441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3212869589670892441 + (216198556500000000 : Int) * 1) * (3212869589670892441 : Int) = (3429068146170892441 : Int) * 1 * 3212869589670892441 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G021082E2AtanReduced * ((q11EdgeS001G021082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3429068146170892441) (3212869589670892441) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12851478358683569764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3212869589670892441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13716272584683569764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3429068146170892441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (246307314329107559 : Int) * 3212869589670892441 * (13716272584683569764 : Int) = (246307314329107559 : Int) * 12851478358683569764 * (3429068146170892441 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G021082E2AtanReduced - ((q11EdgeS001G021082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G021082E2AtanReduced * ((q11EdgeS001G021082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (246307314329107559) (13716272584683569764) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G021082E2AtanRatio = N3.frac (246307314329107559) (13716272584683569764) := rfl
  have hInt35 : (13716272584683569764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (13716272584683569764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (246307314329107559 : Int) * 13716272584683569764 = (246307314329107559 : Int) * 13716272584683569764 := rfl
  have hBridge38 : ((q11EdgeS001G021082E2AtanReduced - ((q11EdgeS001G021082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G021082E2AtanReduced * ((q11EdgeS001G021082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G021082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G021082E2AtanDown_exact : rdn q11EdgeS001G021082E2AtanRatio = q11EdgeS001G021082E2AtanDown := by
  have hBridge1 : q11EdgeS001G021082E2AtanRatio = N3.frac (246307314329107559) (13716272584683569764) := rfl
  have hInt2 : 0 < (13716272584683569764 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (19744267579 : Int) * 13716272584683569764 ≤ (246307314329107559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12637603108146077428 rfl
  have hInt4 : (246307314329107559 : Int) * 1099511627776 < ((19744267579 : Int)+1) * 13716272584683569764 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078669476537492335 rfl
  have hBridge5 : (rdn q11EdgeS001G021082E2AtanRatio) = N3.frac (19744267579) 1099511627776 := root129_rdn_cert (19744267579 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G021082E2AtanDown = N3.frac (19744267579) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19744267579 : Int) * 1099511627776 = (19744267579 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G021082E2AtanRatio) = q11EdgeS001G021082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G021082E2AtanUp_exact : rup q11EdgeS001G021082E2AtanRatio = q11EdgeS001G021082E2AtanUp := by
  have hBridge1 : q11EdgeS001G021082E2AtanRatio = N3.frac (246307314329107559) (13716272584683569764) := rfl
  have hInt2 : 0 < (13716272584683569764 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((19744267580 : Int)-1) * 13716272584683569764 < (246307314329107559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12637603108146077427 rfl
  have hInt4 : (246307314329107559 : Int) * 1099511627776 ≤ (19744267580 : Int) * 13716272584683569764 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1078669476537492336 rfl
  have hBridge5 : (rup q11EdgeS001G021082E2AtanRatio) = N3.frac (19744267580) 1099511627776 := root129_rup_cert (19744267580 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G021082E2AtanUp = N3.frac (4936066895) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19744267580 : Int) * 274877906944 = (4936066895 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G021082E2AtanRatio) = q11EdgeS001G021082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G021082E2AtanH0 : Rat := ((8946534262592959027474053779805661763020254930837749538767550553620410485405267793969148436232142717457888486406356353976093 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G021082E2AtanH1 : Rat := ((2466587811328676340578713984470908123013539990902978180523401058033078050643212467138043891166344667 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G021082E2AtanH2 : Rat := ((1224143062285809744258030015961858780319748866947233897262103061430810397293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G021082E2AtanH3 : Rat := ((144652382884442947094055225049508570698927343999695 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G021082E2AtanH4 : Rat := ((13294675490840840567076767 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G021082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G021082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G021082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G021082E2AtanP1 : Rat := ((389836102231150521241 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G021082E2AtanP2 : Rat := ((151972186602776040405149848633985992180081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G021082E2AtanP3 : Rat := ((59244244872771284117904316474599588246543373004180273087600521 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G021082E2AtanP4 : Rat := ((23095545500828981420928851195462773146505001865834145252196249835937726883133166561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G021082E2AtanP5 : Rat := ((9003477436945355266627176022424056349750330837905479002319233199360971512463709502109914963790021422201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G021082E2AtanP6 : Rat := ((3509880550544886586678610568564454988014195376641810552101026582143741427263617561981028604544484530881583193118317279471441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G021082E2AtanH6_exact : hsum (-q11EdgeS001G021082E2AtanDown ^ 2) 6 0 = q11EdgeS001G021082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G021082E2AtanDown = N3.frac (19744267579) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19744267579 : Int) * (19744267579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (389836102231150521241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanDown) = N3.frac (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082E2AtanDown ^ 2) = (q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanDown) := pow_two q11EdgeS001G021082E2AtanDown
  have hBridge8 : (q11EdgeS001G021082E2AtanDown ^ 2) = N3.frac (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082E2AtanDown ^ 2)) = N3.frac (-389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G021082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G021082E2AtanH5_exact : hsum (-q11EdgeS001G021082E2AtanDown ^ 2) 5 1 = q11EdgeS001G021082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G021082E2AtanDown = N3.frac (19744267579) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19744267579 : Int) * (19744267579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (389836102231150521241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanDown) = N3.frac (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082E2AtanDown ^ 2) = (q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanDown) := pow_two q11EdgeS001G021082E2AtanDown
  have hBridge8 : (q11EdgeS001G021082E2AtanDown ^ 2) = N3.frac (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082E2AtanDown ^ 2)) = N3.frac (-389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-389836102231150521241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G021082E2AtanDown ^ 2)) * q11EdgeS001G021082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G021082E2AtanDown ^ 2)) * q11EdgeS001G021082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G021082E2AtanDown ^ 2)) * q11EdgeS001G021082E2AtanH6)) = q11EdgeS001G021082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082E2AtanDown ^ 2) 5 0 q11EdgeS001G021082E2AtanH6 q11EdgeS001G021082E2AtanH5 q11EdgeS001G021082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_518abe6b88b22a90 : q11EdgeS001G021082E2AtanH4 = N3.frac (13294675490840840567076767) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G021082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082E2AtanH4_exact : hsum (-q11EdgeS001G021082E2AtanDown ^ 2) 4 2 = q11EdgeS001G021082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G021082E2AtanDown = N3.frac (19744267579) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19744267579 : Int) * (19744267579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (389836102231150521241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanDown) = N3.frac (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082E2AtanDown ^ 2) = (q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanDown) := pow_two q11EdgeS001G021082E2AtanDown
  have hBridge8 : (q11EdgeS001G021082E2AtanDown ^ 2) = N3.frac (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082E2AtanDown ^ 2)) = N3.frac (-389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082E2AtanH4 = N3.frac (13294675490840840567076767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_518abe6b88b22a90
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-389836102231150521241 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-389836102231150521241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G021082E2AtanDown ^ 2)) * q11EdgeS001G021082E2AtanH5) = N3.frac (-389836102231150521241) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-389836102231150521241 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294675490840840567076767 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G021082E2AtanDown ^ 2)) * q11EdgeS001G021082E2AtanH5)) = N3.frac (13294675490840840567076767) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294675490840840567076767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294675490840840567076767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G021082E2AtanDown ^ 2)) * q11EdgeS001G021082E2AtanH5)) = q11EdgeS001G021082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082E2AtanDown ^ 2) 4 1 q11EdgeS001G021082E2AtanH5 q11EdgeS001G021082E2AtanH4 q11EdgeS001G021082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ffbeb11cea8a9d77 : q11EdgeS001G021082E2AtanH3 = N3.frac (144652382884442947094055225049508570698927343999695) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G021082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082E2AtanH3_exact : hsum (-q11EdgeS001G021082E2AtanDown ^ 2) 3 3 = q11EdgeS001G021082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G021082E2AtanDown = N3.frac (19744267579) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19744267579 : Int) * (19744267579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (389836102231150521241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanDown) = N3.frac (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082E2AtanDown ^ 2) = (q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanDown) := pow_two q11EdgeS001G021082E2AtanDown
  have hBridge8 : (q11EdgeS001G021082E2AtanDown ^ 2) = N3.frac (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082E2AtanDown ^ 2)) = N3.frac (-389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082E2AtanH3 = N3.frac (144652382884442947094055225049508570698927343999695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ffbeb11cea8a9d77
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082E2AtanH4 = N3.frac (13294675490840840567076767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_518abe6b88b22a90
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-389836102231150521241 : Int) * (13294675490840840567076767 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-5182744473777401158510484200492606715711107847 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082E2AtanDown ^ 2)) * q11EdgeS001G021082E2AtanH4) = N3.frac (-5182744473777401158510484200492606715711107847) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-5182744473777401158510484200492606715711107847 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144652382884442947094055225049508570698927343999695 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G021082E2AtanDown ^ 2)) * q11EdgeS001G021082E2AtanH4)) = N3.frac (144652382884442947094055225049508570698927343999695) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144652382884442947094055225049508570698927343999695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144652382884442947094055225049508570698927343999695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G021082E2AtanDown ^ 2)) * q11EdgeS001G021082E2AtanH4)) = q11EdgeS001G021082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082E2AtanDown ^ 2) 3 2 q11EdgeS001G021082E2AtanH4 q11EdgeS001G021082E2AtanH3 q11EdgeS001G021082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0a092c100094a8c1 : q11EdgeS001G021082E2AtanH2 = N3.frac (1224143062285809744258030015961858780319748866947233897262103061430810397293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G021082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082E2AtanH2_exact : hsum (-q11EdgeS001G021082E2AtanDown ^ 2) 2 4 = q11EdgeS001G021082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G021082E2AtanDown = N3.frac (19744267579) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19744267579 : Int) * (19744267579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (389836102231150521241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanDown) = N3.frac (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082E2AtanDown ^ 2) = (q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanDown) := pow_two q11EdgeS001G021082E2AtanDown
  have hBridge8 : (q11EdgeS001G021082E2AtanDown ^ 2) = N3.frac (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082E2AtanDown ^ 2)) = N3.frac (-389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082E2AtanH2 = N3.frac (1224143062285809744258030015961858780319748866947233897262103061430810397293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0a092c100094a8c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082E2AtanH3 = N3.frac (144652382884442947094055225049508570698927343999695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ffbeb11cea8a9d77
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-389836102231150521241 : Int) * (144652382884442947094055225049508570698927343999695 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-56390721122119228639030410596750229739494717514008143234007212995021495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082E2AtanDown ^ 2)) * q11EdgeS001G021082E2AtanH3) = N3.frac (-56390721122119228639030410596750229739494717514008143234007212995021495) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-56390721122119228639030410596750229739494717514008143234007212995021495 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224143062285809744258030015961858780319748866947233897262103061430810397293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G021082E2AtanDown ^ 2)) * q11EdgeS001G021082E2AtanH3)) = N3.frac (1224143062285809744258030015961858780319748866947233897262103061430810397293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224143062285809744258030015961858780319748866947233897262103061430810397293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224143062285809744258030015961858780319748866947233897262103061430810397293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G021082E2AtanDown ^ 2)) * q11EdgeS001G021082E2AtanH3)) = q11EdgeS001G021082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082E2AtanDown ^ 2) 2 3 q11EdgeS001G021082E2AtanH3 q11EdgeS001G021082E2AtanH2 q11EdgeS001G021082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f8864f6929a66bf1 : q11EdgeS001G021082E2AtanH1 = N3.frac (2466587811328676340578713984470908123013539990902978180523401058033078050643212467138043891166344667) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G021082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082E2AtanH1_exact : hsum (-q11EdgeS001G021082E2AtanDown ^ 2) 1 5 = q11EdgeS001G021082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G021082E2AtanDown = N3.frac (19744267579) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19744267579 : Int) * (19744267579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (389836102231150521241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanDown) = N3.frac (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082E2AtanDown ^ 2) = (q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanDown) := pow_two q11EdgeS001G021082E2AtanDown
  have hBridge8 : (q11EdgeS001G021082E2AtanDown ^ 2) = N3.frac (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082E2AtanDown ^ 2)) = N3.frac (-389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082E2AtanH1 = N3.frac (2466587811328676340578713984470908123013539990902978180523401058033078050643212467138043891166344667) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f8864f6929a66bf1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082E2AtanH2 = N3.frac (1224143062285809744258030015961858780319748866947233897262103061430810397293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0a092c100094a8c1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-389836102231150521241 : Int) * (1224143062285809744258030015961858780319748866947233897262103061430810397293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-477215159974804587536086154924569352583732418955768765431999001585732633427368138477319245400613 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082E2AtanDown ^ 2)) * q11EdgeS001G021082E2AtanH2) = N3.frac (-477215159974804587536086154924569352583732418955768765431999001585732633427368138477319245400613) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-477215159974804587536086154924569352583732418955768765431999001585732633427368138477319245400613 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466587811328676340578713984470908123013539990902978180523401058033078050643212467138043891166344667 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G021082E2AtanDown ^ 2)) * q11EdgeS001G021082E2AtanH2)) = N3.frac (2466587811328676340578713984470908123013539990902978180523401058033078050643212467138043891166344667) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466587811328676340578713984470908123013539990902978180523401058033078050643212467138043891166344667 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466587811328676340578713984470908123013539990902978180523401058033078050643212467138043891166344667 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G021082E2AtanDown ^ 2)) * q11EdgeS001G021082E2AtanH2)) = q11EdgeS001G021082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082E2AtanDown ^ 2) 1 4 q11EdgeS001G021082E2AtanH2 q11EdgeS001G021082E2AtanH1 q11EdgeS001G021082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a64a8af4621c4acb : q11EdgeS001G021082E2AtanH0 = N3.frac (8946534262592959027474053779805661763020254930837749538767550553620410485405267793969148436232142717457888486406356353976093) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G021082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082E2AtanH0_exact : hsum (-q11EdgeS001G021082E2AtanDown ^ 2) 0 6 = q11EdgeS001G021082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G021082E2AtanDown = N3.frac (19744267579) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19744267579 : Int) * (19744267579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (389836102231150521241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanDown) = N3.frac (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082E2AtanDown ^ 2) = (q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanDown) := pow_two q11EdgeS001G021082E2AtanDown
  have hBridge8 : (q11EdgeS001G021082E2AtanDown ^ 2) = N3.frac (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082E2AtanDown ^ 2)) = N3.frac (-389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082E2AtanH0 = N3.frac (8946534262592959027474053779805661763020254930837749538767550553620410485405267793969148436232142717457888486406356353976093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a64a8af4621c4acb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082E2AtanH1 = N3.frac (2466587811328676340578713984470908123013539990902978180523401058033078050643212467138043891166344667) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f8864f6929a66bf1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-389836102231150521241 : Int) * (2466587811328676340578713984470908123013539990902978180523401058033078050643212467138043891166344667 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-961564978179235683706151184774381532175641315509933190684116792933524883086945422572712883534868467516004479213710571747 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082E2AtanDown ^ 2)) * q11EdgeS001G021082E2AtanH1) = N3.frac (-961564978179235683706151184774381532175641315509933190684116792933524883086945422572712883534868467516004479213710571747) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-961564978179235683706151184774381532175641315509933190684116792933524883086945422572712883534868467516004479213710571747 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946534262592959027474053779805661763020254930837749538767550553620410485405267793969148436232142717457888486406356353976093 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G021082E2AtanDown ^ 2)) * q11EdgeS001G021082E2AtanH1)) = N3.frac (8946534262592959027474053779805661763020254930837749538767550553620410485405267793969148436232142717457888486406356353976093) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946534262592959027474053779805661763020254930837749538767550553620410485405267793969148436232142717457888486406356353976093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946534262592959027474053779805661763020254930837749538767550553620410485405267793969148436232142717457888486406356353976093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G021082E2AtanDown ^ 2)) * q11EdgeS001G021082E2AtanH1)) = q11EdgeS001G021082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082E2AtanDown ^ 2) 0 5 q11EdgeS001G021082E2AtanH1 q11EdgeS001G021082E2AtanH0 q11EdgeS001G021082E2AtanH1_exact hBridge33
theorem q11EdgeS001G021082E2AtanP0_exact : (q11EdgeS001G021082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G021082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G021082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G021082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_42d74d6466253e0b : q11EdgeS001G021082E2AtanP1 = N3.frac (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G021082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082E2AtanP1_exact : (q11EdgeS001G021082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G021082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G021082E2AtanP1 = N3.frac (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_42d74d6466253e0b
  have hBridge2 : q11EdgeS001G021082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G021082E2AtanDown = N3.frac (19744267579) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19744267579 : Int) * (19744267579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (389836102231150521241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanDown) = N3.frac (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082E2AtanDown ^ 2) = (q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanDown) := pow_two q11EdgeS001G021082E2AtanDown
  have hBridge10 : (q11EdgeS001G021082E2AtanDown ^ 2) = N3.frac (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (389836102231150521241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (389836102231150521241 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082E2AtanP0 * (q11EdgeS001G021082E2AtanDown ^ 2)) = N3.frac (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (389836102231150521241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (389836102231150521241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082E2AtanP0 * (q11EdgeS001G021082E2AtanDown ^ 2)) = q11EdgeS001G021082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082E2AtanDown ^ 2) 0 q11EdgeS001G021082E2AtanP0 q11EdgeS001G021082E2AtanP1 q11EdgeS001G021082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_49c0d841fbc1af7d : q11EdgeS001G021082E2AtanP2 = N3.frac (151972186602776040405149848633985992180081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G021082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082E2AtanP2_exact : (q11EdgeS001G021082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G021082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G021082E2AtanP2 = N3.frac (151972186602776040405149848633985992180081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_49c0d841fbc1af7d
  have hBridge2 : q11EdgeS001G021082E2AtanP1 = N3.frac (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_42d74d6466253e0b
  have hBridge3 : q11EdgeS001G021082E2AtanDown = N3.frac (19744267579) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19744267579 : Int) * (19744267579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (389836102231150521241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanDown) = N3.frac (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082E2AtanDown ^ 2) = (q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanDown) := pow_two q11EdgeS001G021082E2AtanDown
  have hBridge10 : (q11EdgeS001G021082E2AtanDown ^ 2) = N3.frac (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (389836102231150521241 : Int) * (389836102231150521241 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (151972186602776040405149848633985992180081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082E2AtanP1 * (q11EdgeS001G021082E2AtanDown ^ 2)) = N3.frac (151972186602776040405149848633985992180081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (151972186602776040405149848633985992180081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (151972186602776040405149848633985992180081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082E2AtanP1 * (q11EdgeS001G021082E2AtanDown ^ 2)) = q11EdgeS001G021082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082E2AtanDown ^ 2) 1 q11EdgeS001G021082E2AtanP1 q11EdgeS001G021082E2AtanP2 q11EdgeS001G021082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e0013642c38a624b : q11EdgeS001G021082E2AtanP3 = N3.frac (59244244872771284117904316474599588246543373004180273087600521) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G021082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082E2AtanP3_exact : (q11EdgeS001G021082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G021082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G021082E2AtanP3 = N3.frac (59244244872771284117904316474599588246543373004180273087600521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e0013642c38a624b
  have hBridge2 : q11EdgeS001G021082E2AtanP2 = N3.frac (151972186602776040405149848633985992180081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_49c0d841fbc1af7d
  have hBridge3 : q11EdgeS001G021082E2AtanDown = N3.frac (19744267579) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19744267579 : Int) * (19744267579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (389836102231150521241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanDown) = N3.frac (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082E2AtanDown ^ 2) = (q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanDown) := pow_two q11EdgeS001G021082E2AtanDown
  have hBridge10 : (q11EdgeS001G021082E2AtanDown ^ 2) = N3.frac (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (151972186602776040405149848633985992180081 : Int) * (389836102231150521241 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (59244244872771284117904316474599588246543373004180273087600521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082E2AtanP2 * (q11EdgeS001G021082E2AtanDown ^ 2)) = N3.frac (59244244872771284117904316474599588246543373004180273087600521) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59244244872771284117904316474599588246543373004180273087600521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (59244244872771284117904316474599588246543373004180273087600521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082E2AtanP2 * (q11EdgeS001G021082E2AtanDown ^ 2)) = q11EdgeS001G021082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082E2AtanDown ^ 2) 2 q11EdgeS001G021082E2AtanP2 q11EdgeS001G021082E2AtanP3 q11EdgeS001G021082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4290ee6d1298839e : q11EdgeS001G021082E2AtanP4 = N3.frac (23095545500828981420928851195462773146505001865834145252196249835937726883133166561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G021082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082E2AtanP4_exact : (q11EdgeS001G021082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G021082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G021082E2AtanP4 = N3.frac (23095545500828981420928851195462773146505001865834145252196249835937726883133166561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4290ee6d1298839e
  have hBridge2 : q11EdgeS001G021082E2AtanP3 = N3.frac (59244244872771284117904316474599588246543373004180273087600521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e0013642c38a624b
  have hBridge3 : q11EdgeS001G021082E2AtanDown = N3.frac (19744267579) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19744267579 : Int) * (19744267579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (389836102231150521241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanDown) = N3.frac (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082E2AtanDown ^ 2) = (q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanDown) := pow_two q11EdgeS001G021082E2AtanDown
  have hBridge10 : (q11EdgeS001G021082E2AtanDown ^ 2) = N3.frac (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59244244872771284117904316474599588246543373004180273087600521 : Int) * (389836102231150521241 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (23095545500828981420928851195462773146505001865834145252196249835937726883133166561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082E2AtanP3 * (q11EdgeS001G021082E2AtanDown ^ 2)) = N3.frac (23095545500828981420928851195462773146505001865834145252196249835937726883133166561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23095545500828981420928851195462773146505001865834145252196249835937726883133166561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (23095545500828981420928851195462773146505001865834145252196249835937726883133166561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082E2AtanP3 * (q11EdgeS001G021082E2AtanDown ^ 2)) = q11EdgeS001G021082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082E2AtanDown ^ 2) 3 q11EdgeS001G021082E2AtanP3 q11EdgeS001G021082E2AtanP4 q11EdgeS001G021082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0cc4eb657e6fb0ec : q11EdgeS001G021082E2AtanP5 = N3.frac (9003477436945355266627176022424056349750330837905479002319233199360971512463709502109914963790021422201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G021082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082E2AtanP5_exact : (q11EdgeS001G021082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G021082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G021082E2AtanP5 = N3.frac (9003477436945355266627176022424056349750330837905479002319233199360971512463709502109914963790021422201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0cc4eb657e6fb0ec
  have hBridge2 : q11EdgeS001G021082E2AtanP4 = N3.frac (23095545500828981420928851195462773146505001865834145252196249835937726883133166561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4290ee6d1298839e
  have hBridge3 : q11EdgeS001G021082E2AtanDown = N3.frac (19744267579) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19744267579 : Int) * (19744267579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (389836102231150521241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanDown) = N3.frac (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082E2AtanDown ^ 2) = (q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanDown) := pow_two q11EdgeS001G021082E2AtanDown
  have hBridge10 : (q11EdgeS001G021082E2AtanDown ^ 2) = N3.frac (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23095545500828981420928851195462773146505001865834145252196249835937726883133166561 : Int) * (389836102231150521241 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (9003477436945355266627176022424056349750330837905479002319233199360971512463709502109914963790021422201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082E2AtanP4 * (q11EdgeS001G021082E2AtanDown ^ 2)) = N3.frac (9003477436945355266627176022424056349750330837905479002319233199360971512463709502109914963790021422201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9003477436945355266627176022424056349750330837905479002319233199360971512463709502109914963790021422201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (9003477436945355266627176022424056349750330837905479002319233199360971512463709502109914963790021422201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082E2AtanP4 * (q11EdgeS001G021082E2AtanDown ^ 2)) = q11EdgeS001G021082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082E2AtanDown ^ 2) 4 q11EdgeS001G021082E2AtanP4 q11EdgeS001G021082E2AtanP5 q11EdgeS001G021082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a6bc86690aa20335 : q11EdgeS001G021082E2AtanP6 = N3.frac (3509880550544886586678610568564454988014195376641810552101026582143741427263617561981028604544484530881583193118317279471441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G021082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082E2AtanP6_exact : (q11EdgeS001G021082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G021082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G021082E2AtanP6 = N3.frac (3509880550544886586678610568564454988014195376641810552101026582143741427263617561981028604544484530881583193118317279471441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a6bc86690aa20335
  have hBridge2 : q11EdgeS001G021082E2AtanP5 = N3.frac (9003477436945355266627176022424056349750330837905479002319233199360971512463709502109914963790021422201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0cc4eb657e6fb0ec
  have hBridge3 : q11EdgeS001G021082E2AtanDown = N3.frac (19744267579) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19744267579 : Int) * (19744267579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (389836102231150521241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanDown) = N3.frac (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082E2AtanDown ^ 2) = (q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanDown) := pow_two q11EdgeS001G021082E2AtanDown
  have hBridge10 : (q11EdgeS001G021082E2AtanDown ^ 2) = N3.frac (389836102231150521241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9003477436945355266627176022424056349750330837905479002319233199360971512463709502109914963790021422201 : Int) * (389836102231150521241 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3509880550544886586678610568564454988014195376641810552101026582143741427263617561981028604544484530881583193118317279471441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082E2AtanP5 * (q11EdgeS001G021082E2AtanDown ^ 2)) = N3.frac (3509880550544886586678610568564454988014195376641810552101026582143741427263617561981028604544484530881583193118317279471441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3509880550544886586678610568564454988014195376641810552101026582143741427263617561981028604544484530881583193118317279471441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3509880550544886586678610568564454988014195376641810552101026582143741427263617561981028604544484530881583193118317279471441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082E2AtanP5 * (q11EdgeS001G021082E2AtanDown ^ 2)) = q11EdgeS001G021082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082E2AtanDown ^ 2) 5 q11EdgeS001G021082E2AtanP5 q11EdgeS001G021082E2AtanP6 q11EdgeS001G021082E2AtanP5_exact hBridge19
def q11EdgeS001G021082E2AtanSeries : QI := ⟨((2776124014707897221833119900198524292946056925900698860069311874537605073672146167540676216943298301530370495839909026626325544778635413547793796304090949458301 : Rat) / (45045 * 2 ^ 520)), ((2776124014848516385282584019404977122661962004058260263707233658861827727034750416654898133631085445943108361610205601135134727319544443216528014057426280015491 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G021082E2AtanShifted : QI := ⟨((3876959263611052795558233762845424194376386726202601233960400317878359949240110156637088565466232566757974497299975189549025437799565254772942074718436139766500543756879847149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3876959263624463284045352381792170652842655723361813609707110475026642748534465344590392351685250984238500330886085475778899237589712872582143923483121061677523435479022379283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS001G021082E2AtanPositive : QI := ⟨((19284413714836033645927616246073227804086777090570112948180671851645974405650236308018213596014636367248176495111767618631329977870019222824959848495493882465961484253123632877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19284413714849444134488459804986315117820418152676124925833181329276262131665728925809462555663179067391060779352288081240634623003429812333466792920733508142027967737897885971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS001G021082E2AtanValue : QI := ⟨((179751223975 : Rat) / 137438953472), ((719004895901 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_d206160454e4afd9 : q11EdgeS001G021082E2AtanSeries.lo = N3.frac (2776124014707897221833119900198524292946056925900698860069311874537605073672146167540676216943298301530370495839909026626325544778635413547793796304090949458301) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c7d4f7413f39a6b7 : q11EdgeS001G021082E2AtanSeries.hi = N3.frac (2776124014848516385282584019404977122661962004058260263707233658861827727034750416654898133631085445943108361610205601135134727319544443216528014057426280015491) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082E2AtanSeries_exact : atser q11EdgeS001G021082E2AtanRatio = q11EdgeS001G021082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G021082E2AtanRatio q11EdgeS001G021082E2AtanDown q11EdgeS001G021082E2AtanUp q11EdgeS001G021082E2AtanH0 q11EdgeS001G021082E2AtanP6 q11EdgeS001G021082E2AtanSeries
    q11EdgeS001G021082E2AtanDown_exact q11EdgeS001G021082E2AtanUp_exact q11EdgeS001G021082E2AtanH0_exact q11EdgeS001G021082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082E2AtanDown = N3.frac (19744267579) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G021082E2AtanUp = N3.frac (4936066895) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G021082E2AtanH0 = N3.frac (8946534262592959027474053779805661763020254930837749538767550553620410485405267793969148436232142717457888486406356353976093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a64a8af4621c4acb
  have hBridge7 : q11EdgeS001G021082E2AtanP6 = N3.frac (3509880550544886586678610568564454988014195376641810552101026582143741427263617561981028604544484530881583193118317279471441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a6bc86690aa20335
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (19744267579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19744267579 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G021082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (19744267579 : Int) * (8946534262592959027474053779805661763020254930837749538767550553620410485405267793969148436232142717457888486406356353976093 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (176642766385326833399831330308319332468240800551254665527610352013090971819658881580277909195736844374004744939950403979330820760988847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanH0) = N3.frac (176642766385326833399831330308319332468240800551254665527610352013090971819658881580277909195736844374004744939950403979330820760988847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19744267579 : Int) * (3509880550544886586678610568564454988014195376641810552101026582143741427263617561981028604544484530881583193118317279471441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (69300020760286075017590463941673925191653511366800593979708389478437854180080230915277046089779277986352267328077287772103454792711339 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanP6) = N3.frac (69300020760286075017590463941673925191653511366800593979708389478437854180080230915277046089779277986352267328077287772103454792711339) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (69300020760286075017590463941673925191653511366800593979708389478437854180080230915277046089779277986352267328077287772103454792711339 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (69300020760286075017590463941673925191653511366800593979708389478437854180080230915277046089779277986352267328077287772103454792711339 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanP6) / (13 : Rat)) = N3.frac (69300020760286075017590463941673925191653511366800593979708389478437854180080230915277046089779277986352267328077287772103454792711339) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((176642766385326833399831330308319332468240800551254665527610352013090971819658881580277909195736844374004744939950403979330820760988847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (69300020760286075017590463941673925191653511366800593979708389478437854180080230915277046089779277986352267328077287772103454792711339 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2776124014707897221833119900198524292946056925900698860069311874537605073672146167540676216943298301530370495839909026626325544778635413547793796304090949458301 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanH0) - ((q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanP6) / (13 : Rat))) = N3.frac (2776124014707897221833119900198524292946056925900698860069311874537605073672146167540676216943298301530370495839909026626325544778635413547793796304090949458301) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((176642766385326833399831330308319332468240800551254665527610352013090971819658881580277909195736844374004744939950403979330820760988847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (69300020760286075017590463941673925191653511366800593979708389478437854180080230915277046089779277986352267328077287772103454792711339 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2776124014707897221833600149342393075445928827815814660370890033371377001788425546679761791272766257530613365769311197022770965991218989152054473245804439037571 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanH0) + ((q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanP6) / (13 : Rat))) = N3.frac (2776124014707897221833600149342393075445928827815814660370890033371377001788425546679761791272766257530613365769311197022770965991218989152054473245804439037571) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4936066895 : Int) * 1099511627776 - (19744267579 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G021082E2AtanUp - q11EdgeS001G021082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2776124014707897221833600149342393075445928827815814660370890033371377001788425546679761791272766257530613365769311197022770965991218989152054473245804439037571 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2776124014848516385282584019404977122661962004058260263707233658861827727034750416654898133631085445943108361610205601135134727319544443216528014057426280015491 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanH0) + ((q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G021082E2AtanUp - q11EdgeS001G021082E2AtanDown)) = N3.frac (2776124014848516385282584019404977122661962004058260263707233658861827727034750416654898133631085445943108361610205601135134727319544443216528014057426280015491) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G021082E2AtanSeries.lo = N3.frac (2776124014707897221833119900198524292946056925900698860069311874537605073672146167540676216943298301530370495839909026626325544778635413547793796304090949458301) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d206160454e4afd9
  have hBridge52 : q11EdgeS001G021082E2AtanSeries.hi = N3.frac (2776124014848516385282584019404977122661962004058260263707233658861827727034750416654898133631085445943108361610205601135134727319544443216528014057426280015491) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7d4f7413f39a6b7
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2776124014707897221833119900198524292946056925900698860069311874537605073672146167540676216943298301530370495839909026626325544778635413547793796304090949458301 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2776124014707897221833119900198524292946056925900698860069311874537605073672146167540676216943298301530370495839909026626325544778635413547793796304090949458301 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanH0) - ((q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanP6) / (13 : Rat))) = q11EdgeS001G021082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2776124014848516385282584019404977122661962004058260263707233658861827727034750416654898133631085445943108361610205601135134727319544443216528014057426280015491 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2776124014848516385282584019404977122661962004058260263707233658861827727034750416654898133631085445943108361610205601135134727319544443216528014057426280015491 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanH0) + ((q11EdgeS001G021082E2AtanDown * q11EdgeS001G021082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G021082E2AtanUp - q11EdgeS001G021082E2AtanDown)) = q11EdgeS001G021082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f70d8405792d3e89 : q11EdgeS001G021082E2AtanShifted.lo = N3.frac (3876959263611052795558233762845424194376386726202601233960400317878359949240110156637088565466232566757974497299975189549025437799565254772942074718436139766500543756879847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c10020f68b12af0f : q11EdgeS001G021082E2AtanShifted.hi = N3.frac (3876959263624463284045352381792170652842655723361813609707110475026642748534465344590392351685250984238500330886085475778899237589712872582143923483121061677523435479022379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082E2AtanShifted_exact : atanS q11EdgeS001G021082E2AtanReduced = q11EdgeS001G021082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G021082E2AtanReduced q11EdgeS001G021082E2AtanRatio q11EdgeS001G021082E2AtanIndex q11EdgeS001G021082E2AtanSeries q11EdgeS001G021082E2AtanShifted
    q11EdgeS001G021082E2AtanIndex_exact q11EdgeS001G021082E2AtanRatio_exact q11EdgeS001G021082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G021082E2AtanSeries.lo = N3.frac (2776124014707897221833119900198524292946056925900698860069311874537605073672146167540676216943298301530370495839909026626325544778635413547793796304090949458301) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d206160454e4afd9
  have hBridge9 : q11EdgeS001G021082E2AtanSeries.hi = N3.frac (2776124014848516385282584019404977122661962004058260263707233658861827727034750416654898133631085445943108361610205601135134727319544443216528014057426280015491) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7d4f7413f39a6b7
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2776124014707897221833119900198524292946056925900698860069311874537605073672146167540676216943298301530370495839909026626325544778635413547793796304090949458301 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3876959263611052795558233762845424194376386726202601233960400317878359949240110156637088565466232566757974497299975189549025437799565254772942074718436139766500543756879847149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G021082E2AtanSeries.lo) = N3.frac (3876959263611052795558233762845424194376386726202601233960400317878359949240110156637088565466232566757974497299975189549025437799565254772942074718436139766500543756879847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2776124014848516385282584019404977122661962004058260263707233658861827727034750416654898133631085445943108361610205601135134727319544443216528014057426280015491 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3876959263624463284045352381792170652842655723361813609707110475026642748534465344590392351685250984238500330886085475778899237589712872582143923483121061677523435479022379283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G021082E2AtanSeries.hi) = N3.frac (3876959263624463284045352381792170652842655723361813609707110475026642748534465344590392351685250984238500330886085475778899237589712872582143923483121061677523435479022379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G021082E2AtanShifted.lo = N3.frac (3876959263611052795558233762845424194376386726202601233960400317878359949240110156637088565466232566757974497299975189549025437799565254772942074718436139766500543756879847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f70d8405792d3e89
  have hBridge21 : q11EdgeS001G021082E2AtanShifted.hi = N3.frac (3876959263624463284045352381792170652842655723361813609707110475026642748534465344590392351685250984238500330886085475778899237589712872582143923483121061677523435479022379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c10020f68b12af0f
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3876959263611052795558233762845424194376386726202601233960400317878359949240110156637088565466232566757974497299975189549025437799565254772942074718436139766500543756879847149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3876959263611052795558233762845424194376386726202601233960400317878359949240110156637088565466232566757974497299975189549025437799565254772942074718436139766500543756879847149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G021082E2AtanSeries.lo) = q11EdgeS001G021082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3876959263624463284045352381792170652842655723361813609707110475026642748534465344590392351685250984238500330886085475778899237589712872582143923483121061677523435479022379283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3876959263624463284045352381792170652842655723361813609707110475026642748534465344590392351685250984238500330886085475778899237589712872582143923483121061677523435479022379283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G021082E2AtanSeries.hi) = q11EdgeS001G021082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G021082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_de7f05f1d7b06d89 : q11EdgeS001G021082E2AtanPositive.lo = N3.frac (19284413714836033645927616246073227804086777090570112948180671851645974405650236308018213596014636367248176495111767618631329977870019222824959848495493882465961484253123632877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1cb9317260df358f : q11EdgeS001G021082E2AtanPositive.hi = N3.frac (19284413714849444134488459804986315117820418152676124925833181329276262131665728925809462555663179067391060779352288081240634623003429812333466792920733508142027967737897885971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082E2AtanPositive_exact : atanP q11EdgeS001G021082E2AtanMagnitude = q11EdgeS001G021082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G021082E2AtanMagnitude q11EdgeS001G021082E2AtanReduced q11EdgeS001G021082E2AtanShifted q11EdgeS001G021082E2AtanPositive
    q11EdgeS001G021082E2AtanReduced_exact q11EdgeS001G021082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082E2AtanMagnitude = N3.frac (3212869589670892441) (864794226000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (864794226000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864794225999999999 rfl
  have hInt7 : (1 : Int) * 864794226000000000 < (3212869589670892441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2348075363670892440 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G021082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G021082E2AtanShifted.lo = N3.frac (3876959263611052795558233762845424194376386726202601233960400317878359949240110156637088565466232566757974497299975189549025437799565254772942074718436139766500543756879847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f70d8405792d3e89
  have hBridge24 : q11EdgeS001G021082E2AtanShifted.hi = N3.frac (3876959263624463284045352381792170652842655723361813609707110475026642748534465344590392351685250984238500330886085475778899237589712872582143923483121061677523435479022379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c10020f68b12af0f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3876959263624463284045352381792170652842655723361813609707110475026642748534465344590392351685250984238500330886085475778899237589712872582143923483121061677523435479022379283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19284413714836033645927616246073227804086777090570112948180671851645974405650236308018213596014636367248176495111767618631329977870019222824959848495493882465961484253123632877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G021082E2AtanShifted.hi) = N3.frac (19284413714836033645927616246073227804086777090570112948180671851645974405650236308018213596014636367248176495111767618631329977870019222824959848495493882465961484253123632877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3876959263611052795558233762845424194376386726202601233960400317878359949240110156637088565466232566757974497299975189549025437799565254772942074718436139766500543756879847149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19284413714849444134488459804986315117820418152676124925833181329276262131665728925809462555663179067391060779352288081240634623003429812333466792920733508142027967737897885971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G021082E2AtanShifted.lo) = N3.frac (19284413714849444134488459804986315117820418152676124925833181329276262131665728925809462555663179067391060779352288081240634623003429812333466792920733508142027967737897885971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G021082E2AtanPositive.lo = N3.frac (19284413714836033645927616246073227804086777090570112948180671851645974405650236308018213596014636367248176495111767618631329977870019222824959848495493882465961484253123632877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de7f05f1d7b06d89
  have hBridge46 : q11EdgeS001G021082E2AtanPositive.hi = N3.frac (19284413714849444134488459804986315117820418152676124925833181329276262131665728925809462555663179067391060779352288081240634623003429812333466792920733508142027967737897885971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1cb9317260df358f
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19284413714836033645927616246073227804086777090570112948180671851645974405650236308018213596014636367248176495111767618631329977870019222824959848495493882465961484253123632877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19284413714836033645927616246073227804086777090570112948180671851645974405650236308018213596014636367248176495111767618631329977870019222824959848495493882465961484253123632877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G021082E2AtanShifted.hi) = q11EdgeS001G021082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19284413714849444134488459804986315117820418152676124925833181329276262131665728925809462555663179067391060779352288081240634623003429812333466792920733508142027967737897885971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19284413714849444134488459804986315117820418152676124925833181329276262131665728925809462555663179067391060779352288081240634623003429812333466792920733508142027967737897885971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G021082E2AtanShifted.lo) = q11EdgeS001G021082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G021082E2AtanValue_exact : atanI q11EdgeS001G021082E2AtanArgument = q11EdgeS001G021082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G021082E2AtanArgument q11EdgeS001G021082E2AtanMagnitude q11EdgeS001G021082E2AtanPositive q11EdgeS001G021082E2AtanValue
    q11EdgeS001G021082E2AtanMagnitude_exact q11EdgeS001G021082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082E2AtanArgument = N3.frac (3212869589670892441) (864794226000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (864794226000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864794225999999999 rfl
  have hInt7 : (0 : Int) * 864794226000000000 ≤ (3212869589670892441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3212869589670892441 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G021082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G021082E2AtanPositive.lo = N3.frac (19284413714836033645927616246073227804086777090570112948180671851645974405650236308018213596014636367248176495111767618631329977870019222824959848495493882465961484253123632877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de7f05f1d7b06d89
  have hBridge10 : q11EdgeS001G021082E2AtanPositive.hi = N3.frac (19284413714849444134488459804986315117820418152676124925833181329276262131665728925809462555663179067391060779352288081240634623003429812333466792920733508142027967737897885971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1cb9317260df358f
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1438009791800 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19284413714836033645927616246073227804086777090570112948180671851645974405650236308018213596014636367248176495111767618631329977870019222824959848495493882465961484253123632877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12123976799850082734762548389641492228534203342886417254439986993104317879677487105917001036444328995365028220578246096980286300479754439875607758140110864072957197164899991552 rfl
  have hInt13 : (19284413714836033645927616246073227804086777090570112948180671851645974405650236308018213596014636367248176495111767618631329977870019222824959848495493882465961484253123632877 : Int) * 1099511627776 < ((1438009791800 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2621011193418088318711864599718428152625660753514568089787498974484716806227369426554689094437706280521140848074348242880732831631186313133110594386233327927042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS001G021082E2AtanPositive.lo) = N3.frac (1438009791800) 1099511627776 := root129_rdn_cert (1438009791800 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1438009791802 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19284413714849444134488459804986315117820418152676124925833181329276262131665728925809462555663179067391060779352288081240634623003429812333466792920733508142027967737897885971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12123976913386440757501721033172456134869079470949062950757617776043073975940191964681036005907260868382176892918746451233581121423031951262078971562550413213317128443444330495 rfl
  have hInt17 : (19284413714849444134488459804986315117820418152676124925833181329276262131665728925809462555663179067391060779352288081240634623003429812333466792920733508142027967737897885971 : Int) * 1099511627776 ≤ (1438009791802 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2621011079881730295972691956187464246290784625451922393469868191545960709964664567790654124974774407503992175733847888627438010687908801746639380963793778786682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS001G021082E2AtanPositive.hi) = N3.frac (1438009791802) 1099511627776 := root129_rup_cert (1438009791802 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G021082E2AtanValue.lo = N3.frac (179751223975) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G021082E2AtanValue.hi = N3.frac (719004895901) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1438009791800 : Int) * 137438953472 = (179751223975 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G021082E2AtanPositive.lo) = q11EdgeS001G021082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1438009791802 : Int) * 549755813888 = (719004895901 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G021082E2AtanPositive.hi) = q11EdgeS001G021082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G021082E2 : EV := ⟨⟨((-673003007105 : Rat) / 1099511627776), ((-673003006845 : Rat) / 1099511627776)⟩, ⟨((-1934106760359 : Rat) / 2199023255552), ((-60440836221 : Rat) / 68719476736)⟩, ⟨((179751223975 : Rat) / 137438953472), ((719004895901 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G021082E2AtU_exact : edge q11EdgeS001G021082E2U q11EdgeS001G021082Y = q11EdgeS001G021082E2 := by
  refine q11Edge082_exact q11EdgeS001G021082E2U q11EdgeS001G021082Y q11EdgeS001G021082E2LogArgument q11EdgeS001G021082E2AtanArgument q11EdgeS001G021082E2LogValue q11EdgeS001G021082E2AtanValue q11EdgeS001G021082E2
    q11EdgeS001G021082E2LogArgument_exact q11EdgeS001G021082E2AtanArgument_exact q11EdgeS001G021082E2LogValue_exact q11EdgeS001G021082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082E2U = N3.frac (3212869589670892441) (8017826439554045000) := rfl
  have hBridge5 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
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
  have hInt17 : 0 < (8017826439554045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8017826439554044999 rfl
  have hInt18 : (0 : Int) * 8017826439554045000 ≤ (3212869589670892441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3212869589670892441 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G021082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1603565287910809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1603565287910808 rfl
  have hInt22 : (0 : Int) * 1603565287910809 ≤ (172958845200000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172958845200000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G021082E2LogValue.lo = N3.frac (-1934106760359) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G021082E2LogValue.hi = N3.frac (-60440836221) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1934106760359 : Int) * (2199023255552 : Int) = (-1934106760359 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082E2LogValue.lo) = N3.frac (-1934106760359) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-60440836221 : Int) * (68719476736 : Int) = (-60440836221 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082E2LogValue.hi) = N3.frac (-60440836221) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G021082E2AtanValue.lo = N3.frac (179751223975) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G021082E2AtanValue.hi = N3.frac (719004895901) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1934106760359 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4133130015911 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4133130015911) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17631386799559036978950307840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3212869589670892441 : Int) * (-4133130015911 : Int) * (17631386799559036978950307840000 : Int) = (-13279207738276423715923899628751 : Int) * 8017826439554045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082E2LogValue.lo) - (1 : Rat))) = N3.frac (-13279207738276423715923899628751) (17631386799559036978950307840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1721815117144437204975616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (172958845200000 : Int) * (179751223975 : Int) * (1721815117144437204975616 : Int) = (242887219703144950546875 : Int) * 1603565287910809 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G021082Y * q11EdgeS001G021082E2AtanValue.lo) = N3.frac (242887219703144950546875) (1721815117144437204975616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17631386799559036978950307840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1721815117144437204975616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17631386799559036978950307840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-13279207738276423715923899628751 : Int) * 1721815117144437204975616 + (242887219703144950546875 : Int) * 17631386799559036978950307840000) * (17631386799559036978950307840000 : Int) = (-10792042608516219422323899628751 : Int) * 17631386799559036978950307840000 * 1721815117144437204975616 := rfl
  have hBridge57 : ((q11EdgeS001G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082E2AtanValue.lo)) = N3.frac (-10792042608516219422323899628751) (17631386799559036978950307840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-60440836221 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-129160312957 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082E2LogValue.hi) - (1 : Rat)) = N3.frac (-129160312957) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (550980837486219905592197120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3212869589670892441 : Int) * (-129160312957 : Int) * (550980837486219905592197120000 : Int) = (-414975241691920642313045658037 : Int) * 8017826439554045000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS001G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082E2LogValue.hi) - (1 : Rat))) = N3.frac (-414975241691920642313045658037) (550980837486219905592197120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (6887260468577748819902464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (172958845200000 : Int) * (719004895901 : Int) * (6887260468577748819902464 : Int) = (971548878813931043165625 : Int) * 1603565287910809 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G021082Y * q11EdgeS001G021082E2AtanValue.hi) = N3.frac (971548878813931043165625) (6887260468577748819902464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (550980837486219905592197120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (6887260468577748819902464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (550980837486219905592197120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-414975241691920642313045658037 : Int) * 6887260468577748819902464 + (971548878813931043165625 : Int) * 550980837486219905592197120000) * (550980837486219905592197120000 : Int) = (-337251331386806158859795658037 : Int) * 550980837486219905592197120000 * 6887260468577748819902464 := rfl
  have hBridge77 : ((q11EdgeS001G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082E2AtanValue.hi)) = N3.frac (-337251331386806158859795658037) (550980837486219905592197120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17631386799559036978950307840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-673003007105 : Int) * 17631386799559036978950307840000 ≤ (-10792042608516219422323899628751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17016237674514489169403103412224 rfl
  have hInt80 : (-10792042608516219422323899628751 : Int) * 1099511627776 < ((-673003007105 : Int)+1) * 17631386799559036978950307840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615149125044547809547204427775 rfl
  have hBridge81 : (rdn ((q11EdgeS001G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082E2AtanValue.lo))) = N3.frac (-673003007105) 1099511627776 := root129_rdn_cert (-673003007105 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (550980837486219905592197120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-673003006845 : Int)-1) * 550980837486219905592197120000 < (-337251331386806158859795658037 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22829336210943904542556684287 rfl
  have hInt84 : (-337251331386806158859795658037 : Int) * 1099511627776 ≤ (-673003006845 : Int) * 550980837486219905592197120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 528151501275276001049640435712 rfl
  have hBridge85 : (rup ((q11EdgeS001G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082E2AtanValue.hi))) = N3.frac (-673003006845) 1099511627776 := root129_rup_cert (-673003006845 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G021082E2.g.lo = N3.frac (-673003007105) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-673003007105 : Int) * 1099511627776 = (-673003007105 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082E2AtanValue.lo))) = q11EdgeS001G021082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G021082E2.g.hi = N3.frac (-673003006845) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-673003006845 : Int) * 1099511627776 = (-673003006845 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082E2AtanValue.hi))) = q11EdgeS001G021082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G021082E2.l.lo = N3.frac (-1934106760359) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1934106760359 : Int) * 2199023255552 = (-1934106760359 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082E2LogValue.lo) = q11EdgeS001G021082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G021082E2.l.hi = N3.frac (-60440836221) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-60440836221 : Int) * 68719476736 = (-60440836221 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082E2LogValue.hi) = q11EdgeS001G021082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G021082E2.a.lo = N3.frac (179751223975) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (179751223975 : Int) * 137438953472 = (179751223975 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G021082E2AtanValue.lo = q11EdgeS001G021082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G021082E2.a.hi = N3.frac (719004895901) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (719004895901 : Int) * 549755813888 = (719004895901 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G021082E2AtanValue.hi = q11EdgeS001G021082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G021082E2_exact : edge (q11EdgeS001G021082X - 2) q11EdgeS001G021082Y = q11EdgeS001G021082E2 := by
  rw [q11EdgeS001G021082E2U_exact]
  exact q11EdgeS001G021082E2AtU_exact

end Li2Lean.P0.Q11Data
end
