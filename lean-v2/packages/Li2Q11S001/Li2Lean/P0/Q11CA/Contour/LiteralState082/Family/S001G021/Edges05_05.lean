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
def q11EdgeS001G021082P05U : Rat := ((6116462167084596533 : Rat) / 4008913219777022500)
def q11EdgeS001G021082P05LogArgument : Rat := ((37598076704707933645114890595395620089 : Rat) / 16071385203702973505024618965506250000)
def q11EdgeS001G021082P05AtanArgument : Rat := ((6116462167084596533 : Rat) / 432397113000000000)
theorem q11EdgeS001G021082P05U_exact : q11EdgeS001G021082X - pinnedEdge 5 = q11EdgeS001G021082P05U := by
  have hBridge1 : q11EdgeS001G021082X = N3.frac (19248522468778982441) (8017826439554045000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4008913219777022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19248522468778982441 : Int) * 32 - (28 : Int) * 8017826439554045000) * (4008913219777022500 : Int) = (6116462167084596533 : Int) * 8017826439554045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G021082X - pinnedEdge 5) = N3.frac (6116462167084596533) (4008913219777022500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G021082P05U = N3.frac (6116462167084596533) (4008913219777022500) := rfl
  have hInt9 : (4008913219777022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4008913219777022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6116462167084596533 : Int) * 4008913219777022500 = (6116462167084596533 : Int) * 4008913219777022500 := rfl
  have hBridge12 : (q11EdgeS001G021082X - pinnedEdge 5) = q11EdgeS001G021082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G021082P05LogArgument_exact : q11EdgeS001G021082P05U ^ 2 + q11EdgeS001G021082Y ^ 2 = q11EdgeS001G021082P05LogArgument := by
  have hBridge1 : q11EdgeS001G021082P05U = N3.frac (6116462167084596533) (4008913219777022500) := rfl
  have hInt2 : (4008913219777022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4008913219777022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16071385203702973505024618965506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6116462167084596533 : Int) * (6116462167084596533 : Int) * (16071385203702973505024618965506250000 : Int) = (37411109441377198876114890595395620089 : Int) * 4008913219777022500 * 4008913219777022500 := rfl
  have hBridge6 : (q11EdgeS001G021082P05U * q11EdgeS001G021082P05U) = N3.frac (37411109441377198876114890595395620089) (16071385203702973505024618965506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P05U ^ 2) = (q11EdgeS001G021082P05U * q11EdgeS001G021082P05U) := pow_two q11EdgeS001G021082P05U
  have hBridge8 : (q11EdgeS001G021082P05U ^ 2) = N3.frac (37411109441377198876114890595395620089) (16071385203702973505024618965506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
  have hInt10 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2571421632592475760803939034481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (172958845200000 : Int) * (172958845200000 : Int) * (2571421632592475760803939034481 : Int) = (29914762132917563040000000000 : Int) * 1603565287910809 * 1603565287910809 := rfl
  have hBridge14 : (q11EdgeS001G021082Y * q11EdgeS001G021082Y) = N3.frac (29914762132917563040000000000) (2571421632592475760803939034481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G021082Y ^ 2) = (q11EdgeS001G021082Y * q11EdgeS001G021082Y) := pow_two q11EdgeS001G021082Y
  have hBridge16 : (q11EdgeS001G021082Y ^ 2) = N3.frac (29914762132917563040000000000) (2571421632592475760803939034481) := hBridge15.trans hBridge14
  have hInt17 : (16071385203702973505024618965506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2571421632592475760803939034481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16071385203702973505024618965506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((37411109441377198876114890595395620089 : Int) * 2571421632592475760803939034481 + (29914762132917563040000000000 : Int) * 16071385203702973505024618965506250000) * (16071385203702973505024618965506250000 : Int) = (37598076704707933645114890595395620089 : Int) * 16071385203702973505024618965506250000 * 2571421632592475760803939034481 := rfl
  have hBridge21 : ((q11EdgeS001G021082P05U ^ 2) + (q11EdgeS001G021082Y ^ 2)) = N3.frac (37598076704707933645114890595395620089) (16071385203702973505024618965506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G021082P05LogArgument = N3.frac (37598076704707933645114890595395620089) (16071385203702973505024618965506250000) := rfl
  have hInt23 : (16071385203702973505024618965506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16071385203702973505024618965506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37598076704707933645114890595395620089 : Int) * 16071385203702973505024618965506250000 = (37598076704707933645114890595395620089 : Int) * 16071385203702973505024618965506250000 := rfl
  have hBridge26 : ((q11EdgeS001G021082P05U ^ 2) + (q11EdgeS001G021082Y ^ 2)) = q11EdgeS001G021082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G021082P05AtanArgument_exact : q11EdgeS001G021082P05U / q11EdgeS001G021082Y = q11EdgeS001G021082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G021082P05U = N3.frac (6116462167084596533) (4008913219777022500) := rfl
  have hBridge2 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
  have hInt3 : (4008913219777022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (432397113000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (172958845200000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6116462167084596533 : Int) * 1603565287910809 * (432397113000000000 : Int) = (6116462167084596533 : Int) * 4008913219777022500 * (172958845200000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G021082P05U / q11EdgeS001G021082Y) = N3.frac (6116462167084596533) (432397113000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G021082P05AtanArgument = N3.frac (6116462167084596533) (432397113000000000) := rfl
  have hInt10 : (432397113000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (432397113000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6116462167084596533 : Int) * 432397113000000000 = (6116462167084596533 : Int) * 432397113000000000 := rfl
  have hBridge13 : (q11EdgeS001G021082P05U / q11EdgeS001G021082Y) = q11EdgeS001G021082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G021082P05LogK : Int := 1
def q11EdgeS001G021082P05LogDown : Rat := ((643060974441 : Rat) / 549755813888)
def q11EdgeS001G021082P05LogUp : Rat := ((1286121948883 : Rat) / 1099511627776)
def q11EdgeS001G021082P05LogY : Rat := ((93305160553 : Rat) / 1192816788329)
theorem q11EdgeS001G021082P05LogK_exact : logRed q11EdgeS001G021082P05LogArgument = q11EdgeS001G021082P05LogK := by
  have hBridge1 : q11EdgeS001G021082P05LogArgument = N3.frac (37598076704707933645114890595395620089) (16071385203702973505024618965506250000) := rfl
  have hInt2 : (16071385203702973505024618965506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (751090553130028189216079851985782809 : Int) * 37598076704707933645114890595395620089 + (-1757132933523221926089757357773635381 : Int) * 16071385203702973505024618965506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G021082P05LogArgument.num = (37598076704707933645114890595395620089 : Int) ∧ q11EdgeS001G021082P05LogArgument.den = (16071385203702973505024618965506250000 : Nat) := N3.canonical hInt2 (751090553130028189216079851985782809) (-1757132933523221926089757357773635381) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 124 ≤ 37598076704707933645114890595395620089 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (37598076704707933645114890595395620089 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 37598076704707933645114890595395620089 = 124 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 123 ≤ 16071385203702973505024618965506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (16071385203702973505024618965506250000 : Nat) < 2 ^ (123 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 16071385203702973505024618965506250000 = 123 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (16071385203702973505024618965506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (32142770407405947010049237931012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37598076704707933645114890595395620089 : Int) * 1 * (32142770407405947010049237931012500000 : Int) = (37598076704707933645114890595395620089 : Int) * 16071385203702973505024618965506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G021082P05LogArgument / pow2z (1 : Int)) = N3.frac (37598076704707933645114890595395620089) (32142770407405947010049237931012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (32142770407405947010049237931012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32142770407405947010049237931012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (37598076704707933645114890595395620089 : Int) * 3 ≤ (4 : Int) * 32142770407405947010049237931012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15776851515499987104852279937863139733 rfl
  have hBridge42 : (q11EdgeS001G021082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (32142770407405947010049237931012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32142770407405947010049237931012499999 rfl
  have hInt45 : (2 : Int) * 32142770407405947010049237931012500000 ≤ (37598076704707933645114890595395620089 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48508689299311906915246195924161860267 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G021082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (124 : Int) - 123 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G021082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G021082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37598076704707933645114890595395620089 : Int) - (Nat.log2 16071385203702973505024618965506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G021082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G021082P05LogDown_exact : rdn (q11EdgeS001G021082P05LogArgument / pow2z q11EdgeS001G021082P05LogK) = q11EdgeS001G021082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G021082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G021082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G021082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P05LogArgument = N3.frac (37598076704707933645114890595395620089) (16071385203702973505024618965506250000) := rfl
  have hInt10 : (16071385203702973505024618965506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (32142770407405947010049237931012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37598076704707933645114890595395620089 : Int) * 1 * (32142770407405947010049237931012500000 : Int) = (37598076704707933645114890595395620089 : Int) * 16071385203702973505024618965506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P05LogArgument / pow2z q11EdgeS001G021082P05LogK) = N3.frac (37598076704707933645114890595395620089) (32142770407405947010049237931012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (32142770407405947010049237931012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1286121948882 : Int) * 32142770407405947010049237931012500000 ≤ (37598076704707933645114890595395620089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 712510120323742466878087254250992064 rfl
  have hInt18 : (37598076704707933645114890595395620089 : Int) * 1099511627776 < ((1286121948882 : Int)+1) * 32142770407405947010049237931012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31430260287082204543171150676761507935 rfl
  have hBridge19 : (rdn (q11EdgeS001G021082P05LogArgument / pow2z q11EdgeS001G021082P05LogK)) = N3.frac (1286121948882) 1099511627776 := root129_rdn_cert (1286121948882 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G021082P05LogDown = N3.frac (643060974441) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1286121948882 : Int) * 549755813888 = (643060974441 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G021082P05LogArgument / pow2z q11EdgeS001G021082P05LogK)) = q11EdgeS001G021082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G021082P05LogUp_exact : rup (q11EdgeS001G021082P05LogArgument / pow2z q11EdgeS001G021082P05LogK) = q11EdgeS001G021082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G021082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G021082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G021082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P05LogArgument = N3.frac (37598076704707933645114890595395620089) (16071385203702973505024618965506250000) := rfl
  have hInt10 : (16071385203702973505024618965506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (32142770407405947010049237931012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37598076704707933645114890595395620089 : Int) * 1 * (32142770407405947010049237931012500000 : Int) = (37598076704707933645114890595395620089 : Int) * 16071385203702973505024618965506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P05LogArgument / pow2z q11EdgeS001G021082P05LogK) = N3.frac (37598076704707933645114890595395620089) (32142770407405947010049237931012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (32142770407405947010049237931012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1286121948883 : Int)-1) * 32142770407405947010049237931012500000 < (37598076704707933645114890595395620089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 712510120323742466878087254250992063 rfl
  have hInt18 : (37598076704707933645114890595395620089 : Int) * 1099511627776 ≤ (1286121948883 : Int) * 32142770407405947010049237931012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31430260287082204543171150676761507936 rfl
  have hBridge19 : (rup (q11EdgeS001G021082P05LogArgument / pow2z q11EdgeS001G021082P05LogK)) = N3.frac (1286121948883) 1099511627776 := root129_rup_cert (1286121948883 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G021082P05LogUp = N3.frac (1286121948883) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1286121948883 : Int) * 1099511627776 = (1286121948883 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G021082P05LogArgument / pow2z q11EdgeS001G021082P05LogK)) = q11EdgeS001G021082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G021082P05LogY_exact : logCoordinate q11EdgeS001G021082P05LogDown = q11EdgeS001G021082P05LogY := by
  have hBridge1 : q11EdgeS001G021082P05LogDown = N3.frac (643060974441) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((643060974441 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (93305160553 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G021082P05LogDown - (1 : Rat)) = N3.frac (93305160553) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((643060974441 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1192816788329 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G021082P05LogDown + (1 : Rat)) = N3.frac (1192816788329) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1192816788329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1192816788329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93305160553 : Int) * 549755813888 * (1192816788329 : Int) = (93305160553 : Int) * 549755813888 * (1192816788329 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G021082P05LogDown - (1 : Rat)) / (q11EdgeS001G021082P05LogDown + (1 : Rat))) = N3.frac (93305160553) (1192816788329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G021082P05LogDown = ((q11EdgeS001G021082P05LogDown - (1 : Rat)) / (q11EdgeS001G021082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G021082P05LogDown = N3.frac (93305160553) (1192816788329) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G021082P05LogY = N3.frac (93305160553) (1192816788329) := rfl
  have hInt23 : (1192816788329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1192816788329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93305160553 : Int) * 1192816788329 = (93305160553 : Int) * 1192816788329 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G021082P05LogDown = q11EdgeS001G021082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G021082P05LogH0 : Rat := ((1840501277035730758063374749920815903478632486345419568459684725870845433693383193360345745590368759579310487052874924326148 : Rat) / 1836741266722127089647584841478766550866776825223585741483678903865846337746259215130781838671058415842909295535450253318315)
def q11EdgeS001G021082P05LogH1 : Rat := ((431894533450938659092249133637022836519989344695326822430740663339300626816028197405256107811688137 : Rat) / 1290923472709719154855845356123545447064859167825594156269731896879022695666720514550242351375326715)
def q11EdgeS001G021082P05LogH2 : Rat := ((182257754288961761894181239031808865661447452687411395337946442435416815648 : Rat) / 907304388803192456751607735978509587873619434208841314014451178340804759115)
def q11EdgeS001G021082P05LogH3 : Rat := ((18306684700996286919388618112616699274108821531085 : Rat) / 127536801575633302970449886062638982969797599651103)
def q11EdgeS001G021082P05LogH4 : Rat := ((1429934861144273114738812 : Rat) / 12805307014675593515510169)
def q11EdgeS001G021082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G021082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G021082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G021082P05LogP1 : Rat := ((8705852985821107265809 : Rat) / 1422811890519510390612241)
def q11EdgeS001G021082P05LogP2 : Rat := ((75791876210730288507771159321694331780424481 : Rat) / 2024393675803703221753172794645063221742819042081)
def q11EdgeS001G021082P05LogP3 : Rat := ((659832931810170031481217681781440884867491388306403425543317870129 : Rat) / 2880331393026007799211453130090506628170220426059813695283971994732713521)
def q11EdgeS001G021082P05LogP4 : Rat := ((5744408499542663836457687981940671350150195589643007774001643558340782231696792544119361 : Rat) / 4098169754634029063034429701979509355761457675636806845300736180568326017989588935080134448810561)
def q11EdgeS001G021082P05LogP5 : Rat := ((50009975887519646652226171673475014277378004094403101875768754638992541575913880260074125618759530512450228049 : Rat) / 5830924656260720919516142353900846193227862937217732512646599694812210596019870524224704249749391796326696176303016677201)
def q11EdgeS001G021082P05LogP6 : Rat := ((435379497901204494617603748748024130495507429821576557121933449844706776782982609236841305070143913823499435941655891651512910476641 : Rat) / 8296308933651142610063854597115421606841870004432143745401707178955021264102097805379380249584246270125902733004768251927416465715130851856217441)
theorem q11EdgeS001G021082P05LogH6_exact : hsum (q11EdgeS001G021082P05LogY ^ 2) 6 0 = q11EdgeS001G021082P05LogH6 := by
  have hBridge1 : q11EdgeS001G021082P05LogY = N3.frac (93305160553) (1192816788329) := rfl
  have hInt2 : (1192816788329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1192816788329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1422811890519510390612241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93305160553 : Int) * (93305160553 : Int) * (1422811890519510390612241 : Int) = (8705852985821107265809 : Int) * 1192816788329 * 1192816788329 := rfl
  have hBridge6 : (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogY) = N3.frac (8705852985821107265809) (1422811890519510390612241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P05LogY ^ 2) = (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogY) := pow_two q11EdgeS001G021082P05LogY
  have hBridge8 : (q11EdgeS001G021082P05LogY ^ 2) = N3.frac (8705852985821107265809) (1422811890519510390612241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G021082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G021082P05LogH5_exact : hsum (q11EdgeS001G021082P05LogY ^ 2) 5 1 = q11EdgeS001G021082P05LogH5 := by
  have hBridge1 : q11EdgeS001G021082P05LogY = N3.frac (93305160553) (1192816788329) := rfl
  have hInt2 : (1192816788329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1192816788329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1422811890519510390612241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93305160553 : Int) * (93305160553 : Int) * (1422811890519510390612241 : Int) = (8705852985821107265809 : Int) * 1192816788329 * 1192816788329 := rfl
  have hBridge6 : (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogY) = N3.frac (8705852985821107265809) (1422811890519510390612241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P05LogY ^ 2) = (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogY) := pow_two q11EdgeS001G021082P05LogY
  have hBridge8 : (q11EdgeS001G021082P05LogY ^ 2) = N3.frac (8705852985821107265809) (1422811890519510390612241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1422811890519510390612241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8705852985821107265809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1422811890519510390612241 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G021082P05LogY ^ 2) * q11EdgeS001G021082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G021082P05LogY ^ 2) * q11EdgeS001G021082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G021082P05LogY ^ 2) * q11EdgeS001G021082P05LogH6)) = q11EdgeS001G021082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P05LogY ^ 2) 5 0 q11EdgeS001G021082P05LogH6 q11EdgeS001G021082P05LogH5 q11EdgeS001G021082P05LogH6_exact hBridge32
theorem q11EdgeS001G021082P05LogH4_exact : hsum (q11EdgeS001G021082P05LogY ^ 2) 4 2 = q11EdgeS001G021082P05LogH4 := by
  have hBridge1 : q11EdgeS001G021082P05LogY = N3.frac (93305160553) (1192816788329) := rfl
  have hInt2 : (1192816788329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1192816788329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1422811890519510390612241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93305160553 : Int) * (93305160553 : Int) * (1422811890519510390612241 : Int) = (8705852985821107265809 : Int) * 1192816788329 * 1192816788329 := rfl
  have hBridge6 : (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogY) = N3.frac (8705852985821107265809) (1422811890519510390612241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P05LogY ^ 2) = (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogY) := pow_two q11EdgeS001G021082P05LogY
  have hBridge8 : (q11EdgeS001G021082P05LogY ^ 2) = N3.frac (8705852985821107265809) (1422811890519510390612241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P05LogH4 = N3.frac (1429934861144273114738812) (12805307014675593515510169) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1422811890519510390612241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1422811890519510390612241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8705852985821107265809 : Int) * (1 : Int) * (1422811890519510390612241 : Int) = (791441180529191569619 : Int) * 1422811890519510390612241 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G021082P05LogY ^ 2) * q11EdgeS001G021082P05LogH5) = N3.frac (791441180529191569619) (1422811890519510390612241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1422811890519510390612241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12805307014675593515510169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1422811890519510390612241 + (791441180529191569619 : Int) * 9) * (12805307014675593515510169 : Int) = (1429934861144273114738812 : Int) * 9 * 1422811890519510390612241 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G021082P05LogY ^ 2) * q11EdgeS001G021082P05LogH5)) = N3.frac (1429934861144273114738812) (12805307014675593515510169) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12805307014675593515510169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12805307014675593515510169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1429934861144273114738812 : Int) * 12805307014675593515510169 = (1429934861144273114738812 : Int) * 12805307014675593515510169 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G021082P05LogY ^ 2) * q11EdgeS001G021082P05LogH5)) = q11EdgeS001G021082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P05LogY ^ 2) 4 1 q11EdgeS001G021082P05LogH5 q11EdgeS001G021082P05LogH4 q11EdgeS001G021082P05LogH5_exact hBridge32
theorem q11EdgeS001G021082P05LogH3_exact : hsum (q11EdgeS001G021082P05LogY ^ 2) 3 3 = q11EdgeS001G021082P05LogH3 := by
  have hBridge1 : q11EdgeS001G021082P05LogY = N3.frac (93305160553) (1192816788329) := rfl
  have hInt2 : (1192816788329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1192816788329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1422811890519510390612241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93305160553 : Int) * (93305160553 : Int) * (1422811890519510390612241 : Int) = (8705852985821107265809 : Int) * 1192816788329 * 1192816788329 := rfl
  have hBridge6 : (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogY) = N3.frac (8705852985821107265809) (1422811890519510390612241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P05LogY ^ 2) = (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogY) := pow_two q11EdgeS001G021082P05LogY
  have hBridge8 : (q11EdgeS001G021082P05LogY ^ 2) = N3.frac (8705852985821107265809) (1422811890519510390612241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P05LogH3 = N3.frac (18306684700996286919388618112616699274108821531085) (127536801575633302970449886062638982969797599651103) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P05LogH4 = N3.frac (1429934861144273114738812) (12805307014675593515510169) := rfl
  have hInt19 : (1422811890519510390612241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12805307014675593515510169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18219543082233328995778555151805568995685371378729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8705852985821107265809 : Int) * (1429934861144273114738812 : Int) * (18219543082233328995778555151805568995685371378729 : Int) = (12448802680422560515723280115875754060492878908 : Int) * 1422811890519510390612241 * 12805307014675593515510169 := rfl
  have hBridge23 : ((q11EdgeS001G021082P05LogY ^ 2) * q11EdgeS001G021082P05LogH4) = N3.frac (12448802680422560515723280115875754060492878908) (18219543082233328995778555151805568995685371378729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18219543082233328995778555151805568995685371378729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (127536801575633302970449886062638982969797599651103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18219543082233328995778555151805568995685371378729 + (12448802680422560515723280115875754060492878908 : Int) * 7) * (127536801575633302970449886062638982969797599651103 : Int) = (18306684700996286919388618112616699274108821531085 : Int) * 7 * 18219543082233328995778555151805568995685371378729 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G021082P05LogY ^ 2) * q11EdgeS001G021082P05LogH4)) = N3.frac (18306684700996286919388618112616699274108821531085) (127536801575633302970449886062638982969797599651103) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (127536801575633302970449886062638982969797599651103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (127536801575633302970449886062638982969797599651103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18306684700996286919388618112616699274108821531085 : Int) * 127536801575633302970449886062638982969797599651103 = (18306684700996286919388618112616699274108821531085 : Int) * 127536801575633302970449886062638982969797599651103 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G021082P05LogY ^ 2) * q11EdgeS001G021082P05LogH4)) = q11EdgeS001G021082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P05LogY ^ 2) 3 2 q11EdgeS001G021082P05LogH4 q11EdgeS001G021082P05LogH3 q11EdgeS001G021082P05LogH4_exact hBridge32
theorem q11EdgeS001G021082P05LogH2_exact : hsum (q11EdgeS001G021082P05LogY ^ 2) 2 4 = q11EdgeS001G021082P05LogH2 := by
  have hBridge1 : q11EdgeS001G021082P05LogY = N3.frac (93305160553) (1192816788329) := rfl
  have hInt2 : (1192816788329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1192816788329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1422811890519510390612241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93305160553 : Int) * (93305160553 : Int) * (1422811890519510390612241 : Int) = (8705852985821107265809 : Int) * 1192816788329 * 1192816788329 := rfl
  have hBridge6 : (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogY) = N3.frac (8705852985821107265809) (1422811890519510390612241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P05LogY ^ 2) = (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogY) := pow_two q11EdgeS001G021082P05LogY
  have hBridge8 : (q11EdgeS001G021082P05LogY ^ 2) = N3.frac (8705852985821107265809) (1422811890519510390612241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P05LogH2 = N3.frac (182257754288961761894181239031808865661447452687411395337946442435416815648) (907304388803192456751607735978509587873619434208841314014451178340804759115) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P05LogH3 = N3.frac (18306684700996286919388618112616699274108821531085) (127536801575633302970449886062638982969797599651103) := rfl
  have hInt19 : (1422811890519510390612241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (127536801575633302970449886062638982969797599651103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (181460877760638491350321547195701917574723886841768262802890235668160951823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8705852985821107265809 : Int) * (18306684700996286919388618112616699274108821531085 : Int) * (181460877760638491350321547195701917574723886841768262802890235668160951823 : Int) = (159375305664654108771938367221389617344713169128626507011241353451172765 : Int) * 1422811890519510390612241 * 127536801575633302970449886062638982969797599651103 := rfl
  have hBridge23 : ((q11EdgeS001G021082P05LogY ^ 2) * q11EdgeS001G021082P05LogH3) = N3.frac (159375305664654108771938367221389617344713169128626507011241353451172765) (181460877760638491350321547195701917574723886841768262802890235668160951823) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (181460877760638491350321547195701917574723886841768262802890235668160951823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (907304388803192456751607735978509587873619434208841314014451178340804759115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 181460877760638491350321547195701917574723886841768262802890235668160951823 + (159375305664654108771938367221389617344713169128626507011241353451172765 : Int) * 5) * (907304388803192456751607735978509587873619434208841314014451178340804759115 : Int) = (182257754288961761894181239031808865661447452687411395337946442435416815648 : Int) * 5 * 181460877760638491350321547195701917574723886841768262802890235668160951823 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G021082P05LogY ^ 2) * q11EdgeS001G021082P05LogH3)) = N3.frac (182257754288961761894181239031808865661447452687411395337946442435416815648) (907304388803192456751607735978509587873619434208841314014451178340804759115) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (907304388803192456751607735978509587873619434208841314014451178340804759115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (907304388803192456751607735978509587873619434208841314014451178340804759115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182257754288961761894181239031808865661447452687411395337946442435416815648 : Int) * 907304388803192456751607735978509587873619434208841314014451178340804759115 = (182257754288961761894181239031808865661447452687411395337946442435416815648 : Int) * 907304388803192456751607735978509587873619434208841314014451178340804759115 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G021082P05LogY ^ 2) * q11EdgeS001G021082P05LogH3)) = q11EdgeS001G021082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P05LogY ^ 2) 2 3 q11EdgeS001G021082P05LogH3 q11EdgeS001G021082P05LogH2 q11EdgeS001G021082P05LogH3_exact hBridge32
theorem q11EdgeS001G021082P05LogH1_exact : hsum (q11EdgeS001G021082P05LogY ^ 2) 1 5 = q11EdgeS001G021082P05LogH1 := by
  have hBridge1 : q11EdgeS001G021082P05LogY = N3.frac (93305160553) (1192816788329) := rfl
  have hInt2 : (1192816788329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1192816788329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1422811890519510390612241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93305160553 : Int) * (93305160553 : Int) * (1422811890519510390612241 : Int) = (8705852985821107265809 : Int) * 1192816788329 * 1192816788329 := rfl
  have hBridge6 : (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogY) = N3.frac (8705852985821107265809) (1422811890519510390612241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P05LogY ^ 2) = (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogY) := pow_two q11EdgeS001G021082P05LogY
  have hBridge8 : (q11EdgeS001G021082P05LogY ^ 2) = N3.frac (8705852985821107265809) (1422811890519510390612241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P05LogH1 = N3.frac (431894533450938659092249133637022836519989344695326822430740663339300626816028197405256107811688137) (1290923472709719154855845356123545447064859167825594156269731896879022695666720514550242351375326715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P05LogH2 = N3.frac (182257754288961761894181239031808865661447452687411395337946442435416815648) (907304388803192456751607735978509587873619434208841314014451178340804759115) := rfl
  have hInt19 : (1422811890519510390612241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (907304388803192456751607735978509587873619434208841314014451178340804759115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1290923472709719154855845356123545447064859167825594156269731896879022695666720514550242351375326715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8705852985821107265809 : Int) * (182257754288961761894181239031808865661447452687411395337946442435416815648 : Int) * (1290923472709719154855845356123545447064859167825594156269731896879022695666720514550242351375326715 : Int) = (1586709214365607473634014929174354165036288753462103674163364379626394927121359221841990686579232 : Int) * 1422811890519510390612241 * 907304388803192456751607735978509587873619434208841314014451178340804759115 := rfl
  have hBridge23 : ((q11EdgeS001G021082P05LogY ^ 2) * q11EdgeS001G021082P05LogH2) = N3.frac (1586709214365607473634014929174354165036288753462103674163364379626394927121359221841990686579232) (1290923472709719154855845356123545447064859167825594156269731896879022695666720514550242351375326715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1290923472709719154855845356123545447064859167825594156269731896879022695666720514550242351375326715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1290923472709719154855845356123545447064859167825594156269731896879022695666720514550242351375326715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1290923472709719154855845356123545447064859167825594156269731896879022695666720514550242351375326715 + (1586709214365607473634014929174354165036288753462103674163364379626394927121359221841990686579232 : Int) * 3) * (1290923472709719154855845356123545447064859167825594156269731896879022695666720514550242351375326715 : Int) = (431894533450938659092249133637022836519989344695326822430740663339300626816028197405256107811688137 : Int) * 3 * 1290923472709719154855845356123545447064859167825594156269731896879022695666720514550242351375326715 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G021082P05LogY ^ 2) * q11EdgeS001G021082P05LogH2)) = N3.frac (431894533450938659092249133637022836519989344695326822430740663339300626816028197405256107811688137) (1290923472709719154855845356123545447064859167825594156269731896879022695666720514550242351375326715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1290923472709719154855845356123545447064859167825594156269731896879022695666720514550242351375326715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1290923472709719154855845356123545447064859167825594156269731896879022695666720514550242351375326715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (431894533450938659092249133637022836519989344695326822430740663339300626816028197405256107811688137 : Int) * 1290923472709719154855845356123545447064859167825594156269731896879022695666720514550242351375326715 = (431894533450938659092249133637022836519989344695326822430740663339300626816028197405256107811688137 : Int) * 1290923472709719154855845356123545447064859167825594156269731896879022695666720514550242351375326715 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G021082P05LogY ^ 2) * q11EdgeS001G021082P05LogH2)) = q11EdgeS001G021082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P05LogY ^ 2) 1 4 q11EdgeS001G021082P05LogH2 q11EdgeS001G021082P05LogH1 q11EdgeS001G021082P05LogH2_exact hBridge32
theorem q11EdgeS001G021082P05LogH0_exact : hsum (q11EdgeS001G021082P05LogY ^ 2) 0 6 = q11EdgeS001G021082P05LogH0 := by
  have hBridge1 : q11EdgeS001G021082P05LogY = N3.frac (93305160553) (1192816788329) := rfl
  have hInt2 : (1192816788329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1192816788329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1422811890519510390612241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93305160553 : Int) * (93305160553 : Int) * (1422811890519510390612241 : Int) = (8705852985821107265809 : Int) * 1192816788329 * 1192816788329 := rfl
  have hBridge6 : (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogY) = N3.frac (8705852985821107265809) (1422811890519510390612241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P05LogY ^ 2) = (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogY) := pow_two q11EdgeS001G021082P05LogY
  have hBridge8 : (q11EdgeS001G021082P05LogY ^ 2) = N3.frac (8705852985821107265809) (1422811890519510390612241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P05LogH0 = N3.frac (1840501277035730758063374749920815903478632486345419568459684725870845433693383193360345745590368759579310487052874924326148) (1836741266722127089647584841478766550866776825223585741483678903865846337746259215130781838671058415842909295535450253318315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P05LogH1 = N3.frac (431894533450938659092249133637022836519989344695326822430740663339300626816028197405256107811688137) (1290923472709719154855845356123545447064859167825594156269731896879022695666720514550242351375326715) := rfl
  have hInt19 : (1422811890519510390612241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1290923472709719154855845356123545447064859167825594156269731896879022695666720514550242351375326715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1836741266722127089647584841478766550866776825223585741483678903865846337746259215130781838671058415842909295535450253318315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8705852985821107265809 : Int) * (431894533450938659092249133637022836519989344695326822430740663339300626816028197405256107811688137 : Int) * (1836741266722127089647584841478766550866776825223585741483678903865846337746259215130781838671058415842909295535450253318315 : Int) = (3760010313603668415789908442049352611855661121833826976005822004999095947123978229563906919310343736401191517424671007833 : Int) * 1422811890519510390612241 * 1290923472709719154855845356123545447064859167825594156269731896879022695666720514550242351375326715 := rfl
  have hBridge23 : ((q11EdgeS001G021082P05LogY ^ 2) * q11EdgeS001G021082P05LogH1) = N3.frac (3760010313603668415789908442049352611855661121833826976005822004999095947123978229563906919310343736401191517424671007833) (1836741266722127089647584841478766550866776825223585741483678903865846337746259215130781838671058415842909295535450253318315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1836741266722127089647584841478766550866776825223585741483678903865846337746259215130781838671058415842909295535450253318315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1836741266722127089647584841478766550866776825223585741483678903865846337746259215130781838671058415842909295535450253318315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1836741266722127089647584841478766550866776825223585741483678903865846337746259215130781838671058415842909295535450253318315 + (3760010313603668415789908442049352611855661121833826976005822004999095947123978229563906919310343736401191517424671007833 : Int) * 1) * (1836741266722127089647584841478766550866776825223585741483678903865846337746259215130781838671058415842909295535450253318315 : Int) = (1840501277035730758063374749920815903478632486345419568459684725870845433693383193360345745590368759579310487052874924326148 : Int) * 1 * 1836741266722127089647584841478766550866776825223585741483678903865846337746259215130781838671058415842909295535450253318315 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G021082P05LogY ^ 2) * q11EdgeS001G021082P05LogH1)) = N3.frac (1840501277035730758063374749920815903478632486345419568459684725870845433693383193360345745590368759579310487052874924326148) (1836741266722127089647584841478766550866776825223585741483678903865846337746259215130781838671058415842909295535450253318315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1836741266722127089647584841478766550866776825223585741483678903865846337746259215130781838671058415842909295535450253318315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1836741266722127089647584841478766550866776825223585741483678903865846337746259215130781838671058415842909295535450253318315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1840501277035730758063374749920815903478632486345419568459684725870845433693383193360345745590368759579310487052874924326148 : Int) * 1836741266722127089647584841478766550866776825223585741483678903865846337746259215130781838671058415842909295535450253318315 = (1840501277035730758063374749920815903478632486345419568459684725870845433693383193360345745590368759579310487052874924326148 : Int) * 1836741266722127089647584841478766550866776825223585741483678903865846337746259215130781838671058415842909295535450253318315 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G021082P05LogY ^ 2) * q11EdgeS001G021082P05LogH1)) = q11EdgeS001G021082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P05LogY ^ 2) 0 5 q11EdgeS001G021082P05LogH1 q11EdgeS001G021082P05LogH0 q11EdgeS001G021082P05LogH1_exact hBridge32
theorem q11EdgeS001G021082P05LogP0_exact : (q11EdgeS001G021082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G021082P05LogP0 := by
  have hBridge1 : q11EdgeS001G021082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G021082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G021082P05LogP1_exact : (q11EdgeS001G021082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G021082P05LogP1 := by
  have hBridge1 : q11EdgeS001G021082P05LogP1 = N3.frac (8705852985821107265809) (1422811890519510390612241) := rfl
  have hBridge2 : q11EdgeS001G021082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G021082P05LogY = N3.frac (93305160553) (1192816788329) := rfl
  have hInt4 : (1192816788329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1192816788329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1422811890519510390612241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93305160553 : Int) * (93305160553 : Int) * (1422811890519510390612241 : Int) = (8705852985821107265809 : Int) * 1192816788329 * 1192816788329 := rfl
  have hBridge8 : (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogY) = N3.frac (8705852985821107265809) (1422811890519510390612241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P05LogY ^ 2) = (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogY) := pow_two q11EdgeS001G021082P05LogY
  have hBridge10 : (q11EdgeS001G021082P05LogY ^ 2) = N3.frac (8705852985821107265809) (1422811890519510390612241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1422811890519510390612241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1422811890519510390612241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8705852985821107265809 : Int) * (1422811890519510390612241 : Int) = (8705852985821107265809 : Int) * 1 * 1422811890519510390612241 := rfl
  have hBridge15 : (q11EdgeS001G021082P05LogP0 * (q11EdgeS001G021082P05LogY ^ 2)) = N3.frac (8705852985821107265809) (1422811890519510390612241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1422811890519510390612241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1422811890519510390612241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8705852985821107265809 : Int) * 1422811890519510390612241 = (8705852985821107265809 : Int) * 1422811890519510390612241 := rfl
  have hBridge19 : (q11EdgeS001G021082P05LogP0 * (q11EdgeS001G021082P05LogY ^ 2)) = q11EdgeS001G021082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P05LogY ^ 2) 0 q11EdgeS001G021082P05LogP0 q11EdgeS001G021082P05LogP1 q11EdgeS001G021082P05LogP0_exact hBridge19
theorem q11EdgeS001G021082P05LogP2_exact : (q11EdgeS001G021082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G021082P05LogP2 := by
  have hBridge1 : q11EdgeS001G021082P05LogP2 = N3.frac (75791876210730288507771159321694331780424481) (2024393675803703221753172794645063221742819042081) := rfl
  have hBridge2 : q11EdgeS001G021082P05LogP1 = N3.frac (8705852985821107265809) (1422811890519510390612241) := rfl
  have hBridge3 : q11EdgeS001G021082P05LogY = N3.frac (93305160553) (1192816788329) := rfl
  have hInt4 : (1192816788329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1192816788329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1422811890519510390612241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93305160553 : Int) * (93305160553 : Int) * (1422811890519510390612241 : Int) = (8705852985821107265809 : Int) * 1192816788329 * 1192816788329 := rfl
  have hBridge8 : (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogY) = N3.frac (8705852985821107265809) (1422811890519510390612241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P05LogY ^ 2) = (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogY) := pow_two q11EdgeS001G021082P05LogY
  have hBridge10 : (q11EdgeS001G021082P05LogY ^ 2) = N3.frac (8705852985821107265809) (1422811890519510390612241) := hBridge9.trans hBridge8
  have hInt11 : (1422811890519510390612241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1422811890519510390612241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2024393675803703221753172794645063221742819042081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8705852985821107265809 : Int) * (8705852985821107265809 : Int) * (2024393675803703221753172794645063221742819042081 : Int) = (75791876210730288507771159321694331780424481 : Int) * 1422811890519510390612241 * 1422811890519510390612241 := rfl
  have hBridge15 : (q11EdgeS001G021082P05LogP1 * (q11EdgeS001G021082P05LogY ^ 2)) = N3.frac (75791876210730288507771159321694331780424481) (2024393675803703221753172794645063221742819042081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2024393675803703221753172794645063221742819042081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2024393675803703221753172794645063221742819042081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75791876210730288507771159321694331780424481 : Int) * 2024393675803703221753172794645063221742819042081 = (75791876210730288507771159321694331780424481 : Int) * 2024393675803703221753172794645063221742819042081 := rfl
  have hBridge19 : (q11EdgeS001G021082P05LogP1 * (q11EdgeS001G021082P05LogY ^ 2)) = q11EdgeS001G021082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P05LogY ^ 2) 1 q11EdgeS001G021082P05LogP1 q11EdgeS001G021082P05LogP2 q11EdgeS001G021082P05LogP1_exact hBridge19
theorem q11EdgeS001G021082P05LogP3_exact : (q11EdgeS001G021082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G021082P05LogP3 := by
  have hBridge1 : q11EdgeS001G021082P05LogP3 = N3.frac (659832931810170031481217681781440884867491388306403425543317870129) (2880331393026007799211453130090506628170220426059813695283971994732713521) := rfl
  have hBridge2 : q11EdgeS001G021082P05LogP2 = N3.frac (75791876210730288507771159321694331780424481) (2024393675803703221753172794645063221742819042081) := rfl
  have hBridge3 : q11EdgeS001G021082P05LogY = N3.frac (93305160553) (1192816788329) := rfl
  have hInt4 : (1192816788329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1192816788329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1422811890519510390612241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93305160553 : Int) * (93305160553 : Int) * (1422811890519510390612241 : Int) = (8705852985821107265809 : Int) * 1192816788329 * 1192816788329 := rfl
  have hBridge8 : (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogY) = N3.frac (8705852985821107265809) (1422811890519510390612241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P05LogY ^ 2) = (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogY) := pow_two q11EdgeS001G021082P05LogY
  have hBridge10 : (q11EdgeS001G021082P05LogY ^ 2) = N3.frac (8705852985821107265809) (1422811890519510390612241) := hBridge9.trans hBridge8
  have hInt11 : (2024393675803703221753172794645063221742819042081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1422811890519510390612241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2880331393026007799211453130090506628170220426059813695283971994732713521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75791876210730288507771159321694331780424481 : Int) * (8705852985821107265809 : Int) * (2880331393026007799211453130090506628170220426059813695283971994732713521 : Int) = (659832931810170031481217681781440884867491388306403425543317870129 : Int) * 2024393675803703221753172794645063221742819042081 * 1422811890519510390612241 := rfl
  have hBridge15 : (q11EdgeS001G021082P05LogP2 * (q11EdgeS001G021082P05LogY ^ 2)) = N3.frac (659832931810170031481217681781440884867491388306403425543317870129) (2880331393026007799211453130090506628170220426059813695283971994732713521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2880331393026007799211453130090506628170220426059813695283971994732713521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2880331393026007799211453130090506628170220426059813695283971994732713521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (659832931810170031481217681781440884867491388306403425543317870129 : Int) * 2880331393026007799211453130090506628170220426059813695283971994732713521 = (659832931810170031481217681781440884867491388306403425543317870129 : Int) * 2880331393026007799211453130090506628170220426059813695283971994732713521 := rfl
  have hBridge19 : (q11EdgeS001G021082P05LogP2 * (q11EdgeS001G021082P05LogY ^ 2)) = q11EdgeS001G021082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P05LogY ^ 2) 2 q11EdgeS001G021082P05LogP2 q11EdgeS001G021082P05LogP3 q11EdgeS001G021082P05LogP2_exact hBridge19
theorem q11EdgeS001G021082P05LogP4_exact : (q11EdgeS001G021082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G021082P05LogP4 := by
  have hBridge1 : q11EdgeS001G021082P05LogP4 = N3.frac (5744408499542663836457687981940671350150195589643007774001643558340782231696792544119361) (4098169754634029063034429701979509355761457675636806845300736180568326017989588935080134448810561) := rfl
  have hBridge2 : q11EdgeS001G021082P05LogP3 = N3.frac (659832931810170031481217681781440884867491388306403425543317870129) (2880331393026007799211453130090506628170220426059813695283971994732713521) := rfl
  have hBridge3 : q11EdgeS001G021082P05LogY = N3.frac (93305160553) (1192816788329) := rfl
  have hInt4 : (1192816788329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1192816788329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1422811890519510390612241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93305160553 : Int) * (93305160553 : Int) * (1422811890519510390612241 : Int) = (8705852985821107265809 : Int) * 1192816788329 * 1192816788329 := rfl
  have hBridge8 : (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogY) = N3.frac (8705852985821107265809) (1422811890519510390612241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P05LogY ^ 2) = (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogY) := pow_two q11EdgeS001G021082P05LogY
  have hBridge10 : (q11EdgeS001G021082P05LogY ^ 2) = N3.frac (8705852985821107265809) (1422811890519510390612241) := hBridge9.trans hBridge8
  have hInt11 : (2880331393026007799211453130090506628170220426059813695283971994732713521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1422811890519510390612241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4098169754634029063034429701979509355761457675636806845300736180568326017989588935080134448810561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (659832931810170031481217681781440884867491388306403425543317870129 : Int) * (8705852985821107265809 : Int) * (4098169754634029063034429701979509355761457675636806845300736180568326017989588935080134448810561 : Int) = (5744408499542663836457687981940671350150195589643007774001643558340782231696792544119361 : Int) * 2880331393026007799211453130090506628170220426059813695283971994732713521 * 1422811890519510390612241 := rfl
  have hBridge15 : (q11EdgeS001G021082P05LogP3 * (q11EdgeS001G021082P05LogY ^ 2)) = N3.frac (5744408499542663836457687981940671350150195589643007774001643558340782231696792544119361) (4098169754634029063034429701979509355761457675636806845300736180568326017989588935080134448810561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4098169754634029063034429701979509355761457675636806845300736180568326017989588935080134448810561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4098169754634029063034429701979509355761457675636806845300736180568326017989588935080134448810561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5744408499542663836457687981940671350150195589643007774001643558340782231696792544119361 : Int) * 4098169754634029063034429701979509355761457675636806845300736180568326017989588935080134448810561 = (5744408499542663836457687981940671350150195589643007774001643558340782231696792544119361 : Int) * 4098169754634029063034429701979509355761457675636806845300736180568326017989588935080134448810561 := rfl
  have hBridge19 : (q11EdgeS001G021082P05LogP3 * (q11EdgeS001G021082P05LogY ^ 2)) = q11EdgeS001G021082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P05LogY ^ 2) 3 q11EdgeS001G021082P05LogP3 q11EdgeS001G021082P05LogP4 q11EdgeS001G021082P05LogP3_exact hBridge19
theorem q11EdgeS001G021082P05LogP5_exact : (q11EdgeS001G021082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G021082P05LogP5 := by
  have hBridge1 : q11EdgeS001G021082P05LogP5 = N3.frac (50009975887519646652226171673475014277378004094403101875768754638992541575913880260074125618759530512450228049) (5830924656260720919516142353900846193227862937217732512646599694812210596019870524224704249749391796326696176303016677201) := rfl
  have hBridge2 : q11EdgeS001G021082P05LogP4 = N3.frac (5744408499542663836457687981940671350150195589643007774001643558340782231696792544119361) (4098169754634029063034429701979509355761457675636806845300736180568326017989588935080134448810561) := rfl
  have hBridge3 : q11EdgeS001G021082P05LogY = N3.frac (93305160553) (1192816788329) := rfl
  have hInt4 : (1192816788329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1192816788329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1422811890519510390612241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93305160553 : Int) * (93305160553 : Int) * (1422811890519510390612241 : Int) = (8705852985821107265809 : Int) * 1192816788329 * 1192816788329 := rfl
  have hBridge8 : (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogY) = N3.frac (8705852985821107265809) (1422811890519510390612241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P05LogY ^ 2) = (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogY) := pow_two q11EdgeS001G021082P05LogY
  have hBridge10 : (q11EdgeS001G021082P05LogY ^ 2) = N3.frac (8705852985821107265809) (1422811890519510390612241) := hBridge9.trans hBridge8
  have hInt11 : (4098169754634029063034429701979509355761457675636806845300736180568326017989588935080134448810561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1422811890519510390612241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5830924656260720919516142353900846193227862937217732512646599694812210596019870524224704249749391796326696176303016677201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5744408499542663836457687981940671350150195589643007774001643558340782231696792544119361 : Int) * (8705852985821107265809 : Int) * (5830924656260720919516142353900846193227862937217732512646599694812210596019870524224704249749391796326696176303016677201 : Int) = (50009975887519646652226171673475014277378004094403101875768754638992541575913880260074125618759530512450228049 : Int) * 4098169754634029063034429701979509355761457675636806845300736180568326017989588935080134448810561 * 1422811890519510390612241 := rfl
  have hBridge15 : (q11EdgeS001G021082P05LogP4 * (q11EdgeS001G021082P05LogY ^ 2)) = N3.frac (50009975887519646652226171673475014277378004094403101875768754638992541575913880260074125618759530512450228049) (5830924656260720919516142353900846193227862937217732512646599694812210596019870524224704249749391796326696176303016677201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5830924656260720919516142353900846193227862937217732512646599694812210596019870524224704249749391796326696176303016677201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5830924656260720919516142353900846193227862937217732512646599694812210596019870524224704249749391796326696176303016677201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50009975887519646652226171673475014277378004094403101875768754638992541575913880260074125618759530512450228049 : Int) * 5830924656260720919516142353900846193227862937217732512646599694812210596019870524224704249749391796326696176303016677201 = (50009975887519646652226171673475014277378004094403101875768754638992541575913880260074125618759530512450228049 : Int) * 5830924656260720919516142353900846193227862937217732512646599694812210596019870524224704249749391796326696176303016677201 := rfl
  have hBridge19 : (q11EdgeS001G021082P05LogP4 * (q11EdgeS001G021082P05LogY ^ 2)) = q11EdgeS001G021082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P05LogY ^ 2) 4 q11EdgeS001G021082P05LogP4 q11EdgeS001G021082P05LogP5 q11EdgeS001G021082P05LogP4_exact hBridge19
theorem q11EdgeS001G021082P05LogP6_exact : (q11EdgeS001G021082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G021082P05LogP6 := by
  have hBridge1 : q11EdgeS001G021082P05LogP6 = N3.frac (435379497901204494617603748748024130495507429821576557121933449844706776782982609236841305070143913823499435941655891651512910476641) (8296308933651142610063854597115421606841870004432143745401707178955021264102097805379380249584246270125902733004768251927416465715130851856217441) := rfl
  have hBridge2 : q11EdgeS001G021082P05LogP5 = N3.frac (50009975887519646652226171673475014277378004094403101875768754638992541575913880260074125618759530512450228049) (5830924656260720919516142353900846193227862937217732512646599694812210596019870524224704249749391796326696176303016677201) := rfl
  have hBridge3 : q11EdgeS001G021082P05LogY = N3.frac (93305160553) (1192816788329) := rfl
  have hInt4 : (1192816788329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1192816788329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1422811890519510390612241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93305160553 : Int) * (93305160553 : Int) * (1422811890519510390612241 : Int) = (8705852985821107265809 : Int) * 1192816788329 * 1192816788329 := rfl
  have hBridge8 : (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogY) = N3.frac (8705852985821107265809) (1422811890519510390612241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P05LogY ^ 2) = (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogY) := pow_two q11EdgeS001G021082P05LogY
  have hBridge10 : (q11EdgeS001G021082P05LogY ^ 2) = N3.frac (8705852985821107265809) (1422811890519510390612241) := hBridge9.trans hBridge8
  have hInt11 : (5830924656260720919516142353900846193227862937217732512646599694812210596019870524224704249749391796326696176303016677201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1422811890519510390612241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8296308933651142610063854597115421606841870004432143745401707178955021264102097805379380249584246270125902733004768251927416465715130851856217441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50009975887519646652226171673475014277378004094403101875768754638992541575913880260074125618759530512450228049 : Int) * (8705852985821107265809 : Int) * (8296308933651142610063854597115421606841870004432143745401707178955021264102097805379380249584246270125902733004768251927416465715130851856217441 : Int) = (435379497901204494617603748748024130495507429821576557121933449844706776782982609236841305070143913823499435941655891651512910476641 : Int) * 5830924656260720919516142353900846193227862937217732512646599694812210596019870524224704249749391796326696176303016677201 * 1422811890519510390612241 := rfl
  have hBridge15 : (q11EdgeS001G021082P05LogP5 * (q11EdgeS001G021082P05LogY ^ 2)) = N3.frac (435379497901204494617603748748024130495507429821576557121933449844706776782982609236841305070143913823499435941655891651512910476641) (8296308933651142610063854597115421606841870004432143745401707178955021264102097805379380249584246270125902733004768251927416465715130851856217441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8296308933651142610063854597115421606841870004432143745401707178955021264102097805379380249584246270125902733004768251927416465715130851856217441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8296308933651142610063854597115421606841870004432143745401707178955021264102097805379380249584246270125902733004768251927416465715130851856217441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (435379497901204494617603748748024130495507429821576557121933449844706776782982609236841305070143913823499435941655891651512910476641 : Int) * 8296308933651142610063854597115421606841870004432143745401707178955021264102097805379380249584246270125902733004768251927416465715130851856217441 = (435379497901204494617603748748024130495507429821576557121933449844706776782982609236841305070143913823499435941655891651512910476641 : Int) * 8296308933651142610063854597115421606841870004432143745401707178955021264102097805379380249584246270125902733004768251927416465715130851856217441 := rfl
  have hBridge19 : (q11EdgeS001G021082P05LogP5 * (q11EdgeS001G021082P05LogY ^ 2)) = q11EdgeS001G021082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P05LogY ^ 2) 5 q11EdgeS001G021082P05LogP5 q11EdgeS001G021082P05LogP6 q11EdgeS001G021082P05LogP5_exact hBridge19
def q11EdgeS001G021082P05LogPositive : QI := ⟨((934488702145 : Rat) / 1099511627776), ((934488702147 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G021082P05LogPositive_exact : logPos q11EdgeS001G021082P05LogArgument q11EdgeS001G021082P05LogK = q11EdgeS001G021082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G021082P05LogArgument q11EdgeS001G021082P05LogK q11EdgeS001G021082P05LogDown q11EdgeS001G021082P05LogUp q11EdgeS001G021082P05LogY q11EdgeS001G021082P05LogH0 q11EdgeS001G021082P05LogP6 q11EdgeS001G021082P05LogPositive
    q11EdgeS001G021082P05LogDown_exact q11EdgeS001G021082P05LogUp_exact q11EdgeS001G021082P05LogY_exact q11EdgeS001G021082P05LogH0_exact q11EdgeS001G021082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P05LogDown = N3.frac (643060974441) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G021082P05LogUp = N3.frac (1286121948883) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G021082P05LogY = N3.frac (93305160553) (1192816788329) := rfl
  have hBridge7 : q11EdgeS001G021082P05LogH0 = N3.frac (1840501277035730758063374749920815903478632486345419568459684725870845433693383193360345745590368759579310487052874924326148) (1836741266722127089647584841478766550866776825223585741483678903865846337746259215130781838671058415842909295535450253318315) := rfl
  have hBridge8 : q11EdgeS001G021082P05LogP6 = N3.frac (435379497901204494617603748748024130495507429821576557121933449844706776782982609236841305070143913823499435941655891651512910476641) (8296308933651142610063854597115421606841870004432143745401707178955021264102097805379380249584246270125902733004768251927416465715130851856217441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (643060974441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 643060974440 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G021082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1192816788329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1192816788328 rfl
  have hInt15 : (0 : Int) * 1192816788329 ≤ (93305160553 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93305160553 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G021082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1192816788329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1836741266722127089647584841478766550866776825223585741483678903865846337746259215130781838671058415842909295535450253318315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2190895818762826800352800015064246900253261543811204501497719933480749970863919521126219474510373313068885597288255669528101973213945635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93305160553 : Int) * (1840501277035730758063374749920815903478632486345419568459684725870845433693383193360345745590368759579310487052874924326148 : Int) * (2190895818762826800352800015064246900253261543811204501497719933480749970863919521126219474510373313068885597288255669528101973213945635 : Int) = (171728267151820390298783580390367951910829555343340953051278858255141025932608034630238903375899848883023021731505122614478964476039844 : Int) * 1192816788329 * 1836741266722127089647584841478766550866776825223585741483678903865846337746259215130781838671058415842909295535450253318315 := rfl
  have hBridge21 : (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogH0) = N3.frac (171728267151820390298783580390367951910829555343340953051278858255141025932608034630238903375899848883023021731505122614478964476039844) (2190895818762826800352800015064246900253261543811204501497719933480749970863919521126219474510373313068885597288255669528101973213945635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2190895818762826800352800015064246900253261543811204501497719933480749970863919521126219474510373313068885597288255669528101973213945635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2190895818762826800352800015064246900253261543811204501497719933480749970863919521126219474510373313068885597288255669528101973213945635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (171728267151820390298783580390367951910829555343340953051278858255141025932608034630238903375899848883023021731505122614478964476039844 : Int) * (2190895818762826800352800015064246900253261543811204501497719933480749970863919521126219474510373313068885597288255669528101973213945635 : Int) = (343456534303640780597567160780735903821659110686681906102557716510282051865216069260477806751799697766046043463010245228957928952079688 : Int) * 1 * 2190895818762826800352800015064246900253261543811204501497719933480749970863919521126219474510373313068885597288255669528101973213945635 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogH0)) = N3.frac (343456534303640780597567160780735903821659110686681906102557716510282051865216069260477806751799697766046043463010245228957928952079688) (2190895818762826800352800015064246900253261543811204501497719933480749970863919521126219474510373313068885597288255669528101973213945635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1192816788329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (8296308933651142610063854597115421606841870004432143745401707178955021264102097805379380249584246270125902733004768251927416465715130851856217441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9895976577222946679837529434141259428789891911251270697802529419154831322594166004164071648709535073445776676454591254107004472656754522931115176063895046089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93305160553 : Int) * (435379497901204494617603748748024130495507429821576557121933449844706776782982609236841305070143913823499435941655891651512910476641 : Int) * (9895976577222946679837529434141259428789891911251270697802529419154831322594166004164071648709535073445776676454591254107004472656754522931115176063895046089 : Int) = (40623153953156411902380742117069064237401544184706580805842976135541538724943325193050338772151830806117410974841141711222784437375304261142473 : Int) * 1192816788329 * 8296308933651142610063854597115421606841870004432143745401707178955021264102097805379380249584246270125902733004768251927416465715130851856217441 := rfl
  have hBridge31 : (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogP6) = N3.frac (40623153953156411902380742117069064237401544184706580805842976135541538724943325193050338772151830806117410974841141711222784437375304261142473) (9895976577222946679837529434141259428789891911251270697802529419154831322594166004164071648709535073445776676454591254107004472656754522931115176063895046089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1192816788329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1192816788329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1422811890519510390612241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (93305160553 : Int) * (93305160553 : Int) * (1422811890519510390612241 : Int) = (8705852985821107265809 : Int) * 1192816788329 * 1192816788329 := rfl
  have hBridge36 : (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogY) = N3.frac (8705852985821107265809) (1422811890519510390612241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G021082P05LogY ^ 2) = (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogY) := pow_two q11EdgeS001G021082P05LogY
  have hBridge38 : (q11EdgeS001G021082P05LogY ^ 2) = N3.frac (8705852985821107265809) (1422811890519510390612241) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1422811890519510390612241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1422811890519510390612241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1422811890519510390612241 - (8705852985821107265809 : Int) * 1) * (1422811890519510390612241 : Int) = (1414106037533689283346432 : Int) * 1 * 1422811890519510390612241 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G021082P05LogY ^ 2)) = N3.frac (1414106037533689283346432) (1422811890519510390612241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9895976577222946679837529434141259428789891911251270697802529419154831322594166004164071648709535073445776676454591254107004472656754522931115176063895046089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1422811890519510390612241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9835425412443901171322271852619543129169912126962657548209885779640192801216666535095159592374512103267550776175615565390609616839223789157757997868518473728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1414106037533689283346432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (40623153953156411902380742117069064237401544184706580805842976135541538724943325193050338772151830806117410974841141711222784437375304261142473 : Int) * 1422811890519510390612241 * (9835425412443901171322271852619543129169912126962657548209885779640192801216666535095159592374512103267550776175615565390609616839223789157757997868518473728 : Int) = (40623153953156411902380742117069064237401544184706580805842976135541538724943325193050338772151830806117410974841141711222784437375304261142473 : Int) * 9895976577222946679837529434141259428789891911251270697802529419154831322594166004164071648709535073445776676454591254107004472656754522931115176063895046089 * (1414106037533689283346432 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogP6) / ((1 : Rat) - (q11EdgeS001G021082P05LogY ^ 2))) = N3.frac (40623153953156411902380742117069064237401544184706580805842976135541538724943325193050338772151830806117410974841141711222784437375304261142473) (9835425412443901171322271852619543129169912126962657548209885779640192801216666535095159592374512103267550776175615565390609616839223789157757997868518473728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9835425412443901171322271852619543129169912126962657548209885779640192801216666535095159592374512103267550776175615565390609616839223789157757997868518473728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4917712706221950585661135926309771564584956063481328774104942889820096400608333267547579796187256051633775388087807782695304808419611894578878998934259236864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (40623153953156411902380742117069064237401544184706580805842976135541538724943325193050338772151830806117410974841141711222784437375304261142473 : Int) * (4917712706221950585661135926309771564584956063481328774104942889820096400608333267547579796187256051633775388087807782695304808419611894578878998934259236864 : Int) = (40623153953156411902380742117069064237401544184706580805842976135541538724943325193050338772151830806117410974841141711222784437375304261142473 : Int) * 1 * 9835425412443901171322271852619543129169912126962657548209885779640192801216666535095159592374512103267550776175615565390609616839223789157757997868518473728 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogP6) / ((1 : Rat) - (q11EdgeS001G021082P05LogY ^ 2)))) = N3.frac (40623153953156411902380742117069064237401544184706580805842976135541538724943325193050338772151830806117410974841141711222784437375304261142473) (4917712706221950585661135926309771564584956063481328774104942889820096400608333267547579796187256051633775388087807782695304808419611894578878998934259236864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G021082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G021082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G021082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G021082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1286121948883 : Int) * 549755813888 - (643060974441 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS001G021082P05LogUp - q11EdgeS001G021082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1286121948882 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (643060974441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1286121948882 : Int) = (1 : Int) * 1099511627776 * (643060974441 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G021082P05LogUp - q11EdgeS001G021082P05LogDown) / q11EdgeS001G021082P05LogDown) = N3.frac (1) (1286121948882) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2190895818762826800352800015064246900253261543811204501497719933480749970863919521126219474510373313068885597288255669528101973213945635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4917712706221950585661135926309771564584956063481328774104942889820096400608333267547579796187256051633775388087807782695304808419611894578878998934259236864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (516359834153304811494419272262526014281420386665539521281019003431110122063874993092495878599661885421546415749219817183007004884059248930782294888097219870720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((343456534303640780597567160780735903821659110686681906102557716510282051865216069260477806751799697766046043463010245228957928952079688 : Int) * 4917712706221950585661135926309771564584956063481328774104942889820096400608333267547579796187256051633775388087807782695304808419611894578878998934259236864 - (40623153953156411902380742117069064237401544184706580805842976135541538724943325193050338772151830806117410974841141711222784437375304261142473 : Int) * 2190895818762826800352800015064246900253261543811204501497719933480749970863919521126219474510373313068885597288255669528101973213945635) * (516359834153304811494419272262526014281420386665539521281019003431110122063874993092495878599661885421546415749219817183007004884059248930782294888097219870720 : Int) = (80947326464858249664763497935340764585786469605691441205165926010428779887632454652510181028806827623523509206102767929908890392958198894406602141437675785871 : Int) * 2190895818762826800352800015064246900253261543811204501497719933480749970863919521126219474510373313068885597288255669528101973213945635 * 4917712706221950585661135926309771564584956063481328774104942889820096400608333267547579796187256051633775388087807782695304808419611894578878998934259236864 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogP6) / ((1 : Rat) - (q11EdgeS001G021082P05LogY ^ 2))))) = N3.frac (80947326464858249664763497935340764585786469605691441205165926010428779887632454652510181028806827623523509206102767929908890392958198894406602141437675785871) (516359834153304811494419272262526014281420386665539521281019003431110122063874993092495878599661885421546415749219817183007004884059248930782294888097219870720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G021082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (516359834153304811494419272262526014281420386665539521281019003431110122063874993092495878599661885421546415749219817183007004884059248930782294888097219870720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (49243911185579758786622931696179009845869101206354095581151867240057956892383097943543994770017803709177629065439206808376980293661045926168660630044672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((80947326464858249664763497935340764585786469605691441205165926010428779887632454652510181028806827623523509206102767929908890392958198894406602141437675785871 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 516359834153304811494419272262526014281420386665539521281019003431110122063874993092495878599661885421546415749219817183007004884059248930782294888097219870720) * (49243911185579758786622931696179009845869101206354095581151867240057956892383097943543994770017803709177629065439206808376980293661045926168660630044672000000000000000000000 : Int) = (41853016821157687619975554383003268111930926488708635605367807760243923888297379296298055657097926607154508745740078034949298110721313944623885287338084967811724447296885599 : Int) * 516359834153304811494419272262526014281420386665539521281019003431110122063874993092495878599661885421546415749219817183007004884059248930782294888097219870720 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogP6) / ((1 : Rat) - (q11EdgeS001G021082P05LogY ^ 2))))) + ((q11EdgeS001G021082P05LogK : Rat) * L2.lo)) = N3.frac (41853016821157687619975554383003268111930926488708635605367807760243923888297379296298055657097926607154508745740078034949298110721313944623885287338084967811724447296885599) (49243911185579758786622931696179009845869101206354095581151867240057956892383097943543994770017803709177629065439206808376980293661045926168660630044672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2190895818762826800352800015064246900253261543811204501497719933480749970863919521126219474510373313068885597288255669528101973213945635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4917712706221950585661135926309771564584956063481328774104942889820096400608333267547579796187256051633775388087807782695304808419611894578878998934259236864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (516359834153304811494419272262526014281420386665539521281019003431110122063874993092495878599661885421546415749219817183007004884059248930782294888097219870720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((343456534303640780597567160780735903821659110686681906102557716510282051865216069260477806751799697766046043463010245228957928952079688 : Int) * 4917712706221950585661135926309771564584956063481328774104942889820096400608333267547579796187256051633775388087807782695304808419611894578878998934259236864 + (40623153953156411902380742117069064237401544184706580805842976135541538724943325193050338772151830806117410974841141711222784437375304261142473 : Int) * 2190895818762826800352800015064246900253261543811204501497719933480749970863919521126219474510373313068885597288255669528101973213945635) * (516359834153304811494419272262526014281420386665539521281019003431110122063874993092495878599661885421546415749219817183007004884059248930782294888097219870720 : Int) = (80947326464866780527093660781840264541631054109181295529444714392398006912620918375642419127097368194665661090572052586213607032717555679138450955332515705201 : Int) * 2190895818762826800352800015064246900253261543811204501497719933480749970863919521126219474510373313068885597288255669528101973213945635 * 4917712706221950585661135926309771564584956063481328774104942889820096400608333267547579796187256051633775388087807782695304808419611894578878998934259236864 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogP6) / ((1 : Rat) - (q11EdgeS001G021082P05LogY ^ 2))))) = N3.frac (80947326464866780527093660781840264541631054109181295529444714392398006912620918375642419127097368194665661090572052586213607032717555679138450955332515705201) (516359834153304811494419272262526014281420386665539521281019003431110122063874993092495878599661885421546415749219817183007004884059248930782294888097219870720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (516359834153304811494419272262526014281420386665539521281019003431110122063874993092495878599661885421546415749219817183007004884059248930782294888097219870720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1286121948882 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (516359834153304811494419272262526014281420386665539521281019003431110122063874993092495878599661885421546415749219817183007004884059248930782294888097219870720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((80947326464866780527093660781840264541631054109181295529444714392398006912620918375642419127097368194665661090572052586213607032717555679138450955332515705201 : Int) * 1286121948882 + (1 : Int) * 516359834153304811494419272262526014281420386665539521281019003431110122063874993092495878599661885421546415749219817183007004884059248930782294888097219870720) * (516359834153304811494419272262526014281420386665539521281019003431110122063874993092495878599661885421546415749219817183007004884059248930782294888097219870720 : Int) = (80947326465268266431756252111462775360904835347600799847226201092442836358289915349313394581374193527194316407580352662395729033165973032862481441239585698161 : Int) * 516359834153304811494419272262526014281420386665539521281019003431110122063874993092495878599661885421546415749219817183007004884059248930782294888097219870720 * 1286121948882 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogP6) / ((1 : Rat) - (q11EdgeS001G021082P05LogY ^ 2))))) + ((q11EdgeS001G021082P05LogUp - q11EdgeS001G021082P05LogDown) / q11EdgeS001G021082P05LogDown)) = N3.frac (80947326465268266431756252111462775360904835347600799847226201092442836358289915349313394581374193527194316407580352662395729033165973032862481441239585698161) (516359834153304811494419272262526014281420386665539521281019003431110122063874993092495878599661885421546415749219817183007004884059248930782294888097219870720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G021082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (516359834153304811494419272262526014281420386665539521281019003431110122063874993092495878599661885421546415749219817183007004884059248930782294888097219870720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (49243911185579758786622931696179009845869101206354095581151867240057956892383097943543994770017803709177629065439206808376980293661045926168660630044672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((80947326465268266431756252111462775360904835347600799847226201092442836358289915349313394581374193527194316407580352662395729033165973032862481441239585698161 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 516359834153304811494419272262526014281420386665539521281019003431110122063874993092495878599661885421546415749219817183007004884059248930782294888097219870720) * (49243911185579758786622931696179009845869101206354095581151867240057956892383097943543994770017803709177629065439206808376980293661045926168660630044672000000000000000000000 : Int) = (41853016821196789866022489846934858724973069834939322237175296723245136579789314997690641761932601527881599875050423362127145501464282881128143090748230647402024272477711521 : Int) * 516359834153304811494419272262526014281420386665539521281019003431110122063874993092495878599661885421546415749219817183007004884059248930782294888097219870720 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogP6) / ((1 : Rat) - (q11EdgeS001G021082P05LogY ^ 2))))) + ((q11EdgeS001G021082P05LogUp - q11EdgeS001G021082P05LogDown) / q11EdgeS001G021082P05LogDown)) + ((q11EdgeS001G021082P05LogK : Rat) * L2.hi)) = N3.frac (41853016821196789866022489846934858724973069834939322237175296723245136579789314997690641761932601527881599875050423362127145501464282881128143090748230647402024272477711521) (49243911185579758786622931696179009845869101206354095581151867240057956892383097943543994770017803709177629065439206808376980293661045926168660630044672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (49243911185579758786622931696179009845869101206354095581151867240057956892383097943543994770017803709177629065439206808376980293661045926168660630044672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (934488702145 : Int) * 49243911185579758786622931696179009845869101206354095581151867240057956892383097943543994770017803709177629065439206808376980293661045926168660630044672000000000000000000000 ≤ (41853016821157687619975554383003268111930926488708635605367807760243923888297379296298055657097926607154508745740078034949298110721313944623885287338084967811724447296885599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11321163922021664726628302819534274192335411710101532349338202291864073830710432056981425334265187935787661249914154830321594662344471827191754345044271744972608091742797824 rfl
  have hInt114 : (41853016821157687619975554383003268111930926488708635605367807760243923888297379296298055657097926607154508745740078034949298110721313944623885287338084967811724447296885599 : Int) * 1099511627776 < ((934488702145 : Int)+1) * 49243911185579758786622931696179009845869101206354095581151867240057956892383097943543994770017803709177629065439206808376980293661045926168660630044672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37922747263558094059994628876644735653533689496252563231813664948193883061672665886562569435752615773389967815525051978055385631316574098976906285000400255027391908257202175 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogP6) / ((1 : Rat) - (q11EdgeS001G021082P05LogY ^ 2))))) + ((q11EdgeS001G021082P05LogK : Rat) * L2.lo))) = N3.frac (934488702145) 1099511627776 := root129_rdn_cert (934488702145 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (49243911185579758786622931696179009845869101206354095581151867240057956892383097943543994770017803709177629065439206808376980293661045926168660630044672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((934488702147 : Int)-1) * 49243911185579758786622931696179009845869101206354095581151867240057956892383097943543994770017803709177629065439206808376980293661045926168660630044672000000000000000000000 < (41853016821196789866022489846934858724973069834939322237175296723245136579789314997690641761932601527881599875050423362127145501464282881128143090748230647402024272477711521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5070626937205579183850302778164030248496123044562403544803939736094445953617952258450236020695113276117927146465224865460703771483510483262573634623901309430751134058807295 rfl
  have hInt118 : (41853016821196789866022489846934858724973069834939322237175296723245136579789314997690641761932601527881599875050423362127145501464282881128143090748230647402024272477711521 : Int) * 1099511627776 ≤ (934488702147 : Int) * 49243911185579758786622931696179009845869101206354095581151867240057956892383097943543994770017803709177629065439206808376980293661045926168660630044672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44173284248374179602772628918014979597372978161791692036347927503963510938765145685093758749322690433059701918973981942916276522177535442906086995420770690569248865941192704 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogP6) / ((1 : Rat) - (q11EdgeS001G021082P05LogY ^ 2))))) + ((q11EdgeS001G021082P05LogUp - q11EdgeS001G021082P05LogDown) / q11EdgeS001G021082P05LogDown)) + ((q11EdgeS001G021082P05LogK : Rat) * L2.hi))) = N3.frac (934488702147) 1099511627776 := root129_rup_cert (934488702147 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G021082P05LogPositive.lo = N3.frac (934488702145) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G021082P05LogPositive.hi = N3.frac (934488702147) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (934488702145 : Int) * 1099511627776 = (934488702145 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogP6) / ((1 : Rat) - (q11EdgeS001G021082P05LogY ^ 2))))) + ((q11EdgeS001G021082P05LogK : Rat) * L2.lo))) = q11EdgeS001G021082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (934488702147 : Int) * 1099511627776 = (934488702147 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G021082P05LogY * q11EdgeS001G021082P05LogP6) / ((1 : Rat) - (q11EdgeS001G021082P05LogY ^ 2))))) + ((q11EdgeS001G021082P05LogUp - q11EdgeS001G021082P05LogDown) / q11EdgeS001G021082P05LogDown)) + ((q11EdgeS001G021082P05LogK : Rat) * L2.hi))) = q11EdgeS001G021082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G021082P05LogValue : QI := ⟨((934488702145 : Rat) / 1099511627776), ((934488702147 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G021082P05LogValue_exact : logI q11EdgeS001G021082P05LogArgument = q11EdgeS001G021082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G021082P05LogArgument q11EdgeS001G021082P05LogK q11EdgeS001G021082P05LogPositive q11EdgeS001G021082P05LogValue q11EdgeS001G021082P05LogK_exact q11EdgeS001G021082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P05LogArgument = N3.frac (37598076704707933645114890595395620089) (16071385203702973505024618965506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (16071385203702973505024618965506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16071385203702973505024618965506249999 rfl
  have hInt7 : (0 : Int) * 16071385203702973505024618965506250000 < (37598076704707933645114890595395620089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37598076704707933645114890595395620088 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G021082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G021082P05LogPositive.lo = N3.frac (934488702145) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G021082P05LogPositive.hi = N3.frac (934488702147) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G021082P05LogValue.lo = N3.frac (934488702145) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G021082P05LogValue.hi = N3.frac (934488702147) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (934488702145 : Int) * 1099511627776 = (934488702145 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G021082P05LogPositive.lo = q11EdgeS001G021082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (934488702147 : Int) * 1099511627776 = (934488702147 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G021082P05LogPositive.hi = q11EdgeS001G021082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G021082P05AtanMagnitude : Rat := ((6116462167084596533 : Rat) / 432397113000000000)
def q11EdgeS001G021082P05AtanReduced : Rat := ((432397113000000000 : Rat) / 6116462167084596533)
def q11EdgeS001G021082P05AtanRatio : Rat := ((432397113000000000 : Rat) / 6116462167084596533)
def q11EdgeS001G021082P05AtanDown : Rat := ((77728863609 : Rat) / 1099511627776)
def q11EdgeS001G021082P05AtanUp : Rat := ((38864431805 : Rat) / 549755813888)
def q11EdgeS001G021082P05AtanIndex : Nat := 0
theorem q11EdgeS001G021082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G021082P05AtanArgument = q11EdgeS001G021082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G021082P05AtanArgument = N3.frac (6116462167084596533) (432397113000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (432397113000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 432397112999999999 rfl
  have hInt5 : (0 : Int) * 432397113000000000 ≤ (6116462167084596533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6116462167084596533 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G021082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G021082P05AtanMagnitude = N3.frac (6116462167084596533) (432397113000000000) := rfl
  have hInt8 : (432397113000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (432397113000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6116462167084596533 : Int) * 432397113000000000 = (6116462167084596533 : Int) * 432397113000000000 := rfl
  have hBridge11 : q11EdgeS001G021082P05AtanArgument = q11EdgeS001G021082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G021082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G021082P05AtanMagnitude = q11EdgeS001G021082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G021082P05AtanMagnitude = N3.frac (6116462167084596533) (432397113000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (432397113000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 432397112999999999 rfl
  have hInt5 : (1 : Int) * 432397113000000000 < (6116462167084596533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5684065054084596532 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G021082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (432397113000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6116462167084596533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6116462167084596533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 432397113000000000 * (6116462167084596533 : Int) = (432397113000000000 : Int) * 1 * (6116462167084596533 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G021082P05AtanMagnitude) = N3.frac (432397113000000000) (6116462167084596533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G021082P05AtanReduced = N3.frac (432397113000000000) (6116462167084596533) := rfl
  have hInt14 : (6116462167084596533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6116462167084596533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (432397113000000000 : Int) * 6116462167084596533 = (432397113000000000 : Int) * 6116462167084596533 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G021082P05AtanMagnitude) = q11EdgeS001G021082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G021082P05AtanIndex_exact : atIdx q11EdgeS001G021082P05AtanReduced = q11EdgeS001G021082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G021082P05AtanReduced = N3.frac (432397113000000000) (6116462167084596533) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6116462167084596533 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6116462167084596532 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (432397113000000000 : Int) * 8 < (1 : Int) * 6116462167084596533 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2657285263084596532 rfl
  have hBridge13 : q11EdgeS001G021082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G021082P05AtanIndex]
theorem q11EdgeS001G021082P05AtanRatio_exact : (q11EdgeS001G021082P05AtanReduced - (q11EdgeS001G021082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G021082P05AtanReduced * ((q11EdgeS001G021082P05AtanIndex : Rat) / 4)) = q11EdgeS001G021082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G021082P05AtanReduced = N3.frac (432397113000000000) (6116462167084596533) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G021082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G021082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G021082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G021082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6116462167084596533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6116462167084596533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((432397113000000000 : Int) * 1 - (0 : Int) * 6116462167084596533) * (6116462167084596533 : Int) = (432397113000000000 : Int) * 6116462167084596533 * 1 := rfl
  have hBridge16 : (q11EdgeS001G021082P05AtanReduced - ((q11EdgeS001G021082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (432397113000000000) (6116462167084596533) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6116462167084596533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (432397113000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6116462167084596533 * 1 := rfl
  have hBridge22 : (q11EdgeS001G021082P05AtanReduced * ((q11EdgeS001G021082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G021082P05AtanReduced * ((q11EdgeS001G021082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6116462167084596533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6116462167084596533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (432397113000000000 : Int) * 1 * (6116462167084596533 : Int) = (432397113000000000 : Int) * 6116462167084596533 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G021082P05AtanReduced - ((q11EdgeS001G021082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G021082P05AtanReduced * ((q11EdgeS001G021082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (432397113000000000) (6116462167084596533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G021082P05AtanRatio = N3.frac (432397113000000000) (6116462167084596533) := rfl
  have hInt35 : (6116462167084596533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6116462167084596533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (432397113000000000 : Int) * 6116462167084596533 = (432397113000000000 : Int) * 6116462167084596533 := rfl
  have hBridge38 : ((q11EdgeS001G021082P05AtanReduced - ((q11EdgeS001G021082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G021082P05AtanReduced * ((q11EdgeS001G021082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G021082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G021082P05AtanDown_exact : rdn q11EdgeS001G021082P05AtanRatio = q11EdgeS001G021082P05AtanDown := by
  have hBridge1 : q11EdgeS001G021082P05AtanRatio = N3.frac (432397113000000000) (6116462167084596533) := rfl
  have hInt2 : 0 < (6116462167084596533 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (77728863609 : Int) * 6116462167084596533 ≤ (432397113000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5345837609648732403 rfl
  have hInt4 : (432397113000000000 : Int) * 1099511627776 < ((77728863609 : Int)+1) * 6116462167084596533 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 770624557435864129 rfl
  have hBridge5 : (rdn q11EdgeS001G021082P05AtanRatio) = N3.frac (77728863609) 1099511627776 := root129_rdn_cert (77728863609 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G021082P05AtanDown = N3.frac (77728863609) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77728863609 : Int) * 1099511627776 = (77728863609 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G021082P05AtanRatio) = q11EdgeS001G021082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G021082P05AtanUp_exact : rup q11EdgeS001G021082P05AtanRatio = q11EdgeS001G021082P05AtanUp := by
  have hBridge1 : q11EdgeS001G021082P05AtanRatio = N3.frac (432397113000000000) (6116462167084596533) := rfl
  have hInt2 : 0 < (6116462167084596533 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((77728863610 : Int)-1) * 6116462167084596533 < (432397113000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5345837609648732402 rfl
  have hInt4 : (432397113000000000 : Int) * 1099511627776 ≤ (77728863610 : Int) * 6116462167084596533 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 770624557435864130 rfl
  have hBridge5 : (rup q11EdgeS001G021082P05AtanRatio) = N3.frac (77728863610) 1099511627776 := root129_rup_cert (77728863610 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G021082P05AtanUp = N3.frac (38864431805) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77728863610 : Int) * 549755813888 = (38864431805 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G021082P05AtanRatio) = q11EdgeS001G021082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G021082P05AtanH0 : Rat := ((992514989893737795574978235590447449306777221954413112825991955229890414656200996765025356691326286526905558696219056845837 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G021082P05AtanH1 : Rat := ((819897876729323316683389936037853383386339639100737693109133452623889816875521622025591098183524649 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G021082P05AtanH2 : Rat := ((135563450407987619053408702713367502304178317720201554140223754284247007277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G021082P05AtanH3 : Rat := ((16014283247020714411742719104034074894403600067495 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G021082P05AtanH4 : Rat := ((13243808029619402201224007 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G021082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G021082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G021082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G021082P05AtanP1 : Rat := ((6041776237946524504881 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G021082P05AtanP2 : Rat := ((36503060109415258692552341263934222192824161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G021082P05AtanP3 : Rat := ((220543321181398770830576083747546964992705733252476888101619229841 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G021082P05AtanP4 : Rat := ((1332473397351583517911218167353884172939547259536490617867401848352875869856641065353921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G021082P05AtanP5 : Rat := ((8050506109814674755532173365213622536886762484909867797581793291937527327732628663382193269409129437556988401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G021082P05AtanP6 : Rat := ((48639356517721615721491869764560127182224777201714676366433562626091429121984362091033140710013876565888314738751297489477984885281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G021082P05AtanH6_exact : hsum (-q11EdgeS001G021082P05AtanDown ^ 2) 6 0 = q11EdgeS001G021082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G021082P05AtanDown = N3.frac (77728863609) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77728863609 : Int) * (77728863609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6041776237946524504881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanDown) = N3.frac (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P05AtanDown ^ 2) = (q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanDown) := pow_two q11EdgeS001G021082P05AtanDown
  have hBridge8 : (q11EdgeS001G021082P05AtanDown ^ 2) = N3.frac (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P05AtanDown ^ 2)) = N3.frac (-6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G021082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G021082P05AtanH5_exact : hsum (-q11EdgeS001G021082P05AtanDown ^ 2) 5 1 = q11EdgeS001G021082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G021082P05AtanDown = N3.frac (77728863609) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77728863609 : Int) * (77728863609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6041776237946524504881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanDown) = N3.frac (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P05AtanDown ^ 2) = (q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanDown) := pow_two q11EdgeS001G021082P05AtanDown
  have hBridge8 : (q11EdgeS001G021082P05AtanDown ^ 2) = N3.frac (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P05AtanDown ^ 2)) = N3.frac (-6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6041776237946524504881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P05AtanDown ^ 2)) * q11EdgeS001G021082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G021082P05AtanDown ^ 2)) * q11EdgeS001G021082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G021082P05AtanDown ^ 2)) * q11EdgeS001G021082P05AtanH6)) = q11EdgeS001G021082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P05AtanDown ^ 2) 5 0 q11EdgeS001G021082P05AtanH6 q11EdgeS001G021082P05AtanH5 q11EdgeS001G021082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_684f543ec03b888d : q11EdgeS001G021082P05AtanH4 = N3.frac (13243808029619402201224007) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G021082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P05AtanH4_exact : hsum (-q11EdgeS001G021082P05AtanDown ^ 2) 4 2 = q11EdgeS001G021082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G021082P05AtanDown = N3.frac (77728863609) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77728863609 : Int) * (77728863609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6041776237946524504881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanDown) = N3.frac (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P05AtanDown ^ 2) = (q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanDown) := pow_two q11EdgeS001G021082P05AtanDown
  have hBridge8 : (q11EdgeS001G021082P05AtanDown ^ 2) = N3.frac (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P05AtanDown ^ 2)) = N3.frac (-6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P05AtanH4 = N3.frac (13243808029619402201224007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_684f543ec03b888d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6041776237946524504881 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6041776237946524504881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P05AtanDown ^ 2)) * q11EdgeS001G021082P05AtanH5) = N3.frac (-6041776237946524504881) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6041776237946524504881 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13243808029619402201224007 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G021082P05AtanDown ^ 2)) * q11EdgeS001G021082P05AtanH5)) = N3.frac (13243808029619402201224007) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13243808029619402201224007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13243808029619402201224007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G021082P05AtanDown ^ 2)) * q11EdgeS001G021082P05AtanH5)) = q11EdgeS001G021082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P05AtanDown ^ 2) 4 1 q11EdgeS001G021082P05AtanH5 q11EdgeS001G021082P05AtanH4 q11EdgeS001G021082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1302581acd806dc2 : q11EdgeS001G021082P05AtanH3 = N3.frac (16014283247020714411742719104034074894403600067495) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G021082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P05AtanH3_exact : hsum (-q11EdgeS001G021082P05AtanDown ^ 2) 3 3 = q11EdgeS001G021082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G021082P05AtanDown = N3.frac (77728863609) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77728863609 : Int) * (77728863609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6041776237946524504881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanDown) = N3.frac (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P05AtanDown ^ 2) = (q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanDown) := pow_two q11EdgeS001G021082P05AtanDown
  have hBridge8 : (q11EdgeS001G021082P05AtanDown ^ 2) = N3.frac (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P05AtanDown ^ 2)) = N3.frac (-6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P05AtanH3 = N3.frac (16014283247020714411742719104034074894403600067495) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1302581acd806dc2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P05AtanH4 = N3.frac (13243808029619402201224007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_684f543ec03b888d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6041776237946524504881 : Int) * (13243808029619402201224007 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-8890680517031098356830579406434045973093986463 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P05AtanDown ^ 2)) * q11EdgeS001G021082P05AtanH4) = N3.frac (-8890680517031098356830579406434045973093986463) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-8890680517031098356830579406434045973093986463 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16014283247020714411742719104034074894403600067495 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G021082P05AtanDown ^ 2)) * q11EdgeS001G021082P05AtanH4)) = N3.frac (16014283247020714411742719104034074894403600067495) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16014283247020714411742719104034074894403600067495 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16014283247020714411742719104034074894403600067495 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G021082P05AtanDown ^ 2)) * q11EdgeS001G021082P05AtanH4)) = q11EdgeS001G021082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P05AtanDown ^ 2) 3 2 q11EdgeS001G021082P05AtanH4 q11EdgeS001G021082P05AtanH3 q11EdgeS001G021082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_85b2da1d06db6808 : q11EdgeS001G021082P05AtanH2 = N3.frac (135563450407987619053408702713367502304178317720201554140223754284247007277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G021082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P05AtanH2_exact : hsum (-q11EdgeS001G021082P05AtanDown ^ 2) 2 4 = q11EdgeS001G021082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G021082P05AtanDown = N3.frac (77728863609) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77728863609 : Int) * (77728863609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6041776237946524504881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanDown) = N3.frac (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P05AtanDown ^ 2) = (q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanDown) := pow_two q11EdgeS001G021082P05AtanDown
  have hBridge8 : (q11EdgeS001G021082P05AtanDown ^ 2) = N3.frac (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P05AtanDown ^ 2)) = N3.frac (-6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P05AtanH2 = N3.frac (135563450407987619053408702713367502304178317720201554140223754284247007277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_85b2da1d06db6808
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P05AtanH3 = N3.frac (16014283247020714411742719104034074894403600067495) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1302581acd806dc2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6041776237946524504881 : Int) * (16014283247020714411742719104034074894403600067495 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-96754715989594864901040968767444682907588467844221127027984643056943095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P05AtanDown ^ 2)) * q11EdgeS001G021082P05AtanH3) = N3.frac (-96754715989594864901040968767444682907588467844221127027984643056943095) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-96754715989594864901040968767444682907588467844221127027984643056943095 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135563450407987619053408702713367502304178317720201554140223754284247007277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G021082P05AtanDown ^ 2)) * q11EdgeS001G021082P05AtanH3)) = N3.frac (135563450407987619053408702713367502304178317720201554140223754284247007277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135563450407987619053408702713367502304178317720201554140223754284247007277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135563450407987619053408702713367502304178317720201554140223754284247007277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G021082P05AtanDown ^ 2)) * q11EdgeS001G021082P05AtanH3)) = q11EdgeS001G021082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P05AtanDown ^ 2) 2 3 q11EdgeS001G021082P05AtanH3 q11EdgeS001G021082P05AtanH2 q11EdgeS001G021082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_64d8a507420521c4 : q11EdgeS001G021082P05AtanH1 = N3.frac (819897876729323316683389936037853383386339639100737693109133452623889816875521622025591098183524649) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G021082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P05AtanH1_exact : hsum (-q11EdgeS001G021082P05AtanDown ^ 2) 1 5 = q11EdgeS001G021082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G021082P05AtanDown = N3.frac (77728863609) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77728863609 : Int) * (77728863609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6041776237946524504881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanDown) = N3.frac (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P05AtanDown ^ 2) = (q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanDown) := pow_two q11EdgeS001G021082P05AtanDown
  have hBridge8 : (q11EdgeS001G021082P05AtanDown ^ 2) = N3.frac (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P05AtanDown ^ 2)) = N3.frac (-6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P05AtanH1 = N3.frac (819897876729323316683389936037853383386339639100737693109133452623889816875521622025591098183524649) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_64d8a507420521c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P05AtanH2 = N3.frac (135563450407987619053408702713367502304178317720201554140223754284247007277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_85b2da1d06db6808
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6041776237946524504881 : Int) * (135563450407987619053408702713367502304178317720201554140223754284247007277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-819044033409021679564473612474726911900534002191207773492522129221592516674996577749768429019037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P05AtanDown ^ 2)) * q11EdgeS001G021082P05AtanH2) = N3.frac (-819044033409021679564473612474726911900534002191207773492522129221592516674996577749768429019037) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-819044033409021679564473612474726911900534002191207773492522129221592516674996577749768429019037 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819897876729323316683389936037853383386339639100737693109133452623889816875521622025591098183524649 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G021082P05AtanDown ^ 2)) * q11EdgeS001G021082P05AtanH2)) = N3.frac (819897876729323316683389936037853383386339639100737693109133452623889816875521622025591098183524649) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819897876729323316683389936037853383386339639100737693109133452623889816875521622025591098183524649 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819897876729323316683389936037853383386339639100737693109133452623889816875521622025591098183524649 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G021082P05AtanDown ^ 2)) * q11EdgeS001G021082P05AtanH2)) = q11EdgeS001G021082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P05AtanDown ^ 2) 1 4 q11EdgeS001G021082P05AtanH2 q11EdgeS001G021082P05AtanH1 q11EdgeS001G021082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_06d18891f6a8680b : q11EdgeS001G021082P05AtanH0 = N3.frac (992514989893737795574978235590447449306777221954413112825991955229890414656200996765025356691326286526905558696219056845837) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G021082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P05AtanH0_exact : hsum (-q11EdgeS001G021082P05AtanDown ^ 2) 0 6 = q11EdgeS001G021082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G021082P05AtanDown = N3.frac (77728863609) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77728863609 : Int) * (77728863609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6041776237946524504881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanDown) = N3.frac (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P05AtanDown ^ 2) = (q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanDown) := pow_two q11EdgeS001G021082P05AtanDown
  have hBridge8 : (q11EdgeS001G021082P05AtanDown ^ 2) = N3.frac (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P05AtanDown ^ 2)) = N3.frac (-6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P05AtanH0 = N3.frac (992514989893737795574978235590447449306777221954413112825991955229890414656200996765025356691326286526905558696219056845837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_06d18891f6a8680b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P05AtanH1 = N3.frac (819897876729323316683389936037853383386339639100737693109133452623889816875521622025591098183524649) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_64d8a507420521c4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6041776237946524504881 : Int) * (819897876729323316683389936037853383386339639100737693109133452623889816875521622025591098183524649 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1651213169722011442550645630712122310159508284837939613811897038258919820282863167388104321526778575917162513288728103923 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P05AtanDown ^ 2)) * q11EdgeS001G021082P05AtanH1) = N3.frac (-1651213169722011442550645630712122310159508284837939613811897038258919820282863167388104321526778575917162513288728103923) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1651213169722011442550645630712122310159508284837939613811897038258919820282863167388104321526778575917162513288728103923 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992514989893737795574978235590447449306777221954413112825991955229890414656200996765025356691326286526905558696219056845837 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G021082P05AtanDown ^ 2)) * q11EdgeS001G021082P05AtanH1)) = N3.frac (992514989893737795574978235590447449306777221954413112825991955229890414656200996765025356691326286526905558696219056845837) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992514989893737795574978235590447449306777221954413112825991955229890414656200996765025356691326286526905558696219056845837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992514989893737795574978235590447449306777221954413112825991955229890414656200996765025356691326286526905558696219056845837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G021082P05AtanDown ^ 2)) * q11EdgeS001G021082P05AtanH1)) = q11EdgeS001G021082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P05AtanDown ^ 2) 0 5 q11EdgeS001G021082P05AtanH1 q11EdgeS001G021082P05AtanH0 q11EdgeS001G021082P05AtanH1_exact hBridge33
theorem q11EdgeS001G021082P05AtanP0_exact : (q11EdgeS001G021082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G021082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G021082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G021082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2a3978a7fb9ca593 : q11EdgeS001G021082P05AtanP1 = N3.frac (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G021082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P05AtanP1_exact : (q11EdgeS001G021082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G021082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G021082P05AtanP1 = N3.frac (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2a3978a7fb9ca593
  have hBridge2 : q11EdgeS001G021082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G021082P05AtanDown = N3.frac (77728863609) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77728863609 : Int) * (77728863609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6041776237946524504881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanDown) = N3.frac (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P05AtanDown ^ 2) = (q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanDown) := pow_two q11EdgeS001G021082P05AtanDown
  have hBridge10 : (q11EdgeS001G021082P05AtanDown ^ 2) = N3.frac (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6041776237946524504881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6041776237946524504881 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P05AtanP0 * (q11EdgeS001G021082P05AtanDown ^ 2)) = N3.frac (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6041776237946524504881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6041776237946524504881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P05AtanP0 * (q11EdgeS001G021082P05AtanDown ^ 2)) = q11EdgeS001G021082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P05AtanDown ^ 2) 0 q11EdgeS001G021082P05AtanP0 q11EdgeS001G021082P05AtanP1 q11EdgeS001G021082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7c70d197b008f6a6 : q11EdgeS001G021082P05AtanP2 = N3.frac (36503060109415258692552341263934222192824161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G021082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P05AtanP2_exact : (q11EdgeS001G021082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G021082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G021082P05AtanP2 = N3.frac (36503060109415258692552341263934222192824161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7c70d197b008f6a6
  have hBridge2 : q11EdgeS001G021082P05AtanP1 = N3.frac (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2a3978a7fb9ca593
  have hBridge3 : q11EdgeS001G021082P05AtanDown = N3.frac (77728863609) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77728863609 : Int) * (77728863609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6041776237946524504881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanDown) = N3.frac (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P05AtanDown ^ 2) = (q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanDown) := pow_two q11EdgeS001G021082P05AtanDown
  have hBridge10 : (q11EdgeS001G021082P05AtanDown ^ 2) = N3.frac (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6041776237946524504881 : Int) * (6041776237946524504881 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (36503060109415258692552341263934222192824161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P05AtanP1 * (q11EdgeS001G021082P05AtanDown ^ 2)) = N3.frac (36503060109415258692552341263934222192824161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36503060109415258692552341263934222192824161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (36503060109415258692552341263934222192824161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P05AtanP1 * (q11EdgeS001G021082P05AtanDown ^ 2)) = q11EdgeS001G021082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P05AtanDown ^ 2) 1 q11EdgeS001G021082P05AtanP1 q11EdgeS001G021082P05AtanP2 q11EdgeS001G021082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_db18378ad9b9d538 : q11EdgeS001G021082P05AtanP3 = N3.frac (220543321181398770830576083747546964992705733252476888101619229841) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G021082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P05AtanP3_exact : (q11EdgeS001G021082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G021082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G021082P05AtanP3 = N3.frac (220543321181398770830576083747546964992705733252476888101619229841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_db18378ad9b9d538
  have hBridge2 : q11EdgeS001G021082P05AtanP2 = N3.frac (36503060109415258692552341263934222192824161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7c70d197b008f6a6
  have hBridge3 : q11EdgeS001G021082P05AtanDown = N3.frac (77728863609) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77728863609 : Int) * (77728863609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6041776237946524504881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanDown) = N3.frac (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P05AtanDown ^ 2) = (q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanDown) := pow_two q11EdgeS001G021082P05AtanDown
  have hBridge10 : (q11EdgeS001G021082P05AtanDown ^ 2) = N3.frac (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36503060109415258692552341263934222192824161 : Int) * (6041776237946524504881 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (220543321181398770830576083747546964992705733252476888101619229841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P05AtanP2 * (q11EdgeS001G021082P05AtanDown ^ 2)) = N3.frac (220543321181398770830576083747546964992705733252476888101619229841) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (220543321181398770830576083747546964992705733252476888101619229841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (220543321181398770830576083747546964992705733252476888101619229841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P05AtanP2 * (q11EdgeS001G021082P05AtanDown ^ 2)) = q11EdgeS001G021082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P05AtanDown ^ 2) 2 q11EdgeS001G021082P05AtanP2 q11EdgeS001G021082P05AtanP3 q11EdgeS001G021082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6d41d33882652118 : q11EdgeS001G021082P05AtanP4 = N3.frac (1332473397351583517911218167353884172939547259536490617867401848352875869856641065353921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G021082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P05AtanP4_exact : (q11EdgeS001G021082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G021082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G021082P05AtanP4 = N3.frac (1332473397351583517911218167353884172939547259536490617867401848352875869856641065353921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6d41d33882652118
  have hBridge2 : q11EdgeS001G021082P05AtanP3 = N3.frac (220543321181398770830576083747546964992705733252476888101619229841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_db18378ad9b9d538
  have hBridge3 : q11EdgeS001G021082P05AtanDown = N3.frac (77728863609) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77728863609 : Int) * (77728863609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6041776237946524504881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanDown) = N3.frac (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P05AtanDown ^ 2) = (q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanDown) := pow_two q11EdgeS001G021082P05AtanDown
  have hBridge10 : (q11EdgeS001G021082P05AtanDown ^ 2) = N3.frac (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (220543321181398770830576083747546964992705733252476888101619229841 : Int) * (6041776237946524504881 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1332473397351583517911218167353884172939547259536490617867401848352875869856641065353921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P05AtanP3 * (q11EdgeS001G021082P05AtanDown ^ 2)) = N3.frac (1332473397351583517911218167353884172939547259536490617867401848352875869856641065353921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1332473397351583517911218167353884172939547259536490617867401848352875869856641065353921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1332473397351583517911218167353884172939547259536490617867401848352875869856641065353921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P05AtanP3 * (q11EdgeS001G021082P05AtanDown ^ 2)) = q11EdgeS001G021082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P05AtanDown ^ 2) 3 q11EdgeS001G021082P05AtanP3 q11EdgeS001G021082P05AtanP4 q11EdgeS001G021082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1f648de0f7febf5b : q11EdgeS001G021082P05AtanP5 = N3.frac (8050506109814674755532173365213622536886762484909867797581793291937527327732628663382193269409129437556988401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G021082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P05AtanP5_exact : (q11EdgeS001G021082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G021082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G021082P05AtanP5 = N3.frac (8050506109814674755532173365213622536886762484909867797581793291937527327732628663382193269409129437556988401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1f648de0f7febf5b
  have hBridge2 : q11EdgeS001G021082P05AtanP4 = N3.frac (1332473397351583517911218167353884172939547259536490617867401848352875869856641065353921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6d41d33882652118
  have hBridge3 : q11EdgeS001G021082P05AtanDown = N3.frac (77728863609) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77728863609 : Int) * (77728863609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6041776237946524504881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanDown) = N3.frac (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P05AtanDown ^ 2) = (q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanDown) := pow_two q11EdgeS001G021082P05AtanDown
  have hBridge10 : (q11EdgeS001G021082P05AtanDown ^ 2) = N3.frac (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1332473397351583517911218167353884172939547259536490617867401848352875869856641065353921 : Int) * (6041776237946524504881 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (8050506109814674755532173365213622536886762484909867797581793291937527327732628663382193269409129437556988401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P05AtanP4 * (q11EdgeS001G021082P05AtanDown ^ 2)) = N3.frac (8050506109814674755532173365213622536886762484909867797581793291937527327732628663382193269409129437556988401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8050506109814674755532173365213622536886762484909867797581793291937527327732628663382193269409129437556988401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (8050506109814674755532173365213622536886762484909867797581793291937527327732628663382193269409129437556988401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P05AtanP4 * (q11EdgeS001G021082P05AtanDown ^ 2)) = q11EdgeS001G021082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P05AtanDown ^ 2) 4 q11EdgeS001G021082P05AtanP4 q11EdgeS001G021082P05AtanP5 q11EdgeS001G021082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_01259dc4004a8d95 : q11EdgeS001G021082P05AtanP6 = N3.frac (48639356517721615721491869764560127182224777201714676366433562626091429121984362091033140710013876565888314738751297489477984885281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G021082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P05AtanP6_exact : (q11EdgeS001G021082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G021082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G021082P05AtanP6 = N3.frac (48639356517721615721491869764560127182224777201714676366433562626091429121984362091033140710013876565888314738751297489477984885281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_01259dc4004a8d95
  have hBridge2 : q11EdgeS001G021082P05AtanP5 = N3.frac (8050506109814674755532173365213622536886762484909867797581793291937527327732628663382193269409129437556988401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1f648de0f7febf5b
  have hBridge3 : q11EdgeS001G021082P05AtanDown = N3.frac (77728863609) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77728863609 : Int) * (77728863609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6041776237946524504881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanDown) = N3.frac (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P05AtanDown ^ 2) = (q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanDown) := pow_two q11EdgeS001G021082P05AtanDown
  have hBridge10 : (q11EdgeS001G021082P05AtanDown ^ 2) = N3.frac (6041776237946524504881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8050506109814674755532173365213622536886762484909867797581793291937527327732628663382193269409129437556988401 : Int) * (6041776237946524504881 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (48639356517721615721491869764560127182224777201714676366433562626091429121984362091033140710013876565888314738751297489477984885281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P05AtanP5 * (q11EdgeS001G021082P05AtanDown ^ 2)) = N3.frac (48639356517721615721491869764560127182224777201714676366433562626091429121984362091033140710013876565888314738751297489477984885281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48639356517721615721491869764560127182224777201714676366433562626091429121984362091033140710013876565888314738751297489477984885281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (48639356517721615721491869764560127182224777201714676366433562626091429121984362091033140710013876565888314738751297489477984885281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P05AtanP5 * (q11EdgeS001G021082P05AtanDown ^ 2)) = q11EdgeS001G021082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P05AtanDown ^ 2) 5 q11EdgeS001G021082P05AtanP5 q11EdgeS001G021082P05AtanP6 q11EdgeS001G021082P05AtanP5_exact hBridge19
def q11EdgeS001G021082P05AtanSeries : QI := ⟨((1212445981459828116297658630479462422161539981668525877402463920132543278206542883984217364532392317568386839565796435312827910710696157231585944672042813246439 : Rat) / (5005 * 2 ^ 520)), ((1212445981475455378917059944139195398449444476580299683775763245962018728258841114570840711153184841298697450513456076319561607411621413542028594791178487706649 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G021082P05AtanShifted : QI := ⟨((1212445981459828116297658630479462422161539981668525877402463920132543278206542883984217364532392317568386839565796435312827910710696157231585944672042813246439 : Rat) / (5005 * 2 ^ 520)), ((1212445981475455378917059944139195398449444476580299683775763245962018728258841114570840711153184841298697450513456076319561607411621413542028594791178487706649 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G021082P05AtanPositive : QI := ⟨((491571605447859958814366268628593279388612893705987169625293992775964723155412053361934342917918962315531114663768648309425673233868170197503270244475205839670281795778374923 : Rat) / (95462799072265625 * 2 ^ 520)), ((491571605448158025195921770459306880126120056346754834324932037801266056754261282308995546983300121050472485407547565452787472794361852306318122749090648668152238898153263861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G021082P05AtanValue : QI := ⟨((1649509062635 : Rat) / 1099511627776), ((1649509062637 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_66af5086672a8d76 : q11EdgeS001G021082P05AtanSeries.lo = N3.frac (1212445981459828116297658630479462422161539981668525877402463920132543278206542883984217364532392317568386839565796435312827910710696157231585944672042813246439) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eeea0c0de0e86188 : q11EdgeS001G021082P05AtanSeries.hi = N3.frac (1212445981475455378917059944139195398449444476580299683775763245962018728258841114570840711153184841298697450513456076319561607411621413542028594791178487706649) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P05AtanSeries_exact : atser q11EdgeS001G021082P05AtanRatio = q11EdgeS001G021082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G021082P05AtanRatio q11EdgeS001G021082P05AtanDown q11EdgeS001G021082P05AtanUp q11EdgeS001G021082P05AtanH0 q11EdgeS001G021082P05AtanP6 q11EdgeS001G021082P05AtanSeries
    q11EdgeS001G021082P05AtanDown_exact q11EdgeS001G021082P05AtanUp_exact q11EdgeS001G021082P05AtanH0_exact q11EdgeS001G021082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P05AtanDown = N3.frac (77728863609) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G021082P05AtanUp = N3.frac (38864431805) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G021082P05AtanH0 = N3.frac (992514989893737795574978235590447449306777221954413112825991955229890414656200996765025356691326286526905558696219056845837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_06d18891f6a8680b
  have hBridge7 : q11EdgeS001G021082P05AtanP6 = N3.frac (48639356517721615721491869764560127182224777201714676366433562626091429121984362091033140710013876565888314738751297489477984885281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_01259dc4004a8d95
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (77728863609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77728863609 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G021082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (77728863609 : Int) * (992514989893737795574978235590447449306777221954413112825991955229890414656200996765025356691326286526905558696219056845837 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (77147062279338358515455807007353359370448428284642497262492657238195386280828301903638506171686676438766296480722354933556681912445733 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanH0) = N3.frac (77147062279338358515455807007353359370448428284642497262492657238195386280828301903638506171686676438766296480722354933556681912445733) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (77728863609 : Int) * (48639356517721615721491869764560127182224777201714676366433562626091429121984362091033140710013876565888314738751297489477984885281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3780681908795508659846951674931885067626843196292492760220090095123420558986613104404785036147574032087294118255264069531418399756170360639129 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanP6) = N3.frac (3780681908795508659846951674931885067626843196292492760220090095123420558986613104404785036147574032087294118255264069531418399756170360639129) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3780681908795508659846951674931885067626843196292492760220090095123420558986613104404785036147574032087294118255264069531418399756170360639129 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3780681908795508659846951674931885067626843196292492760220090095123420558986613104404785036147574032087294118255264069531418399756170360639129 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanP6) / (13 : Rat)) = N3.frac (3780681908795508659846951674931885067626843196292492760220090095123420558986613104404785036147574032087294118255264069531418399756170360639129) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((77147062279338358515455807007353359370448428284642497262492657238195386280828301903638506171686676438766296480722354933556681912445733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3780681908795508659846951674931885067626843196292492760220090095123420558986613104404785036147574032087294118255264069531418399756170360639129 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1212445981459828116297658630479462422161539981668525877402463920132543278206542883984217364532392317568386839565796435312827910710696157231585944672042813246439 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanH0) - ((q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanP6) / (13 : Rat))) = N3.frac (1212445981459828116297658630479462422161539981668525877402463920132543278206542883984217364532392317568386839565796435312827910710696157231585944672042813246439) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((77147062279338358515455807007353359370448428284642497262492657238195386280828301903638506171686676438766296480722354933556681912445733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3780681908795508659846951674931885067626843196292492760220090095123420558986613104404785036147574032087294118255264069531418399756170360639129 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1212445981459831027422728403021130504314329679220027950071725065351968647675916129018047784224482709252864673197801142529298967264029696423753756923220505375769 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanH0) + ((q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanP6) / (13 : Rat))) = N3.frac (1212445981459831027422728403021130504314329679220027950071725065351968647675916129018047784224482709252864673197801142529298967264029696423753756923220505375769) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((38864431805 : Int) * 1099511627776 - (77728863609 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G021082P05AtanUp - q11EdgeS001G021082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1212445981459831027422728403021130504314329679220027950071725065351968647675916129018047784224482709252864673197801142529298967264029696423753756923220505375769 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1212445981475455378917059944139195398449444476580299683775763245962018728258841114570840711153184841298697450513456076319561607411621413542028594791178487706649 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanH0) + ((q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G021082P05AtanUp - q11EdgeS001G021082P05AtanDown)) = N3.frac (1212445981475455378917059944139195398449444476580299683775763245962018728258841114570840711153184841298697450513456076319561607411621413542028594791178487706649) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G021082P05AtanSeries.lo = N3.frac (1212445981459828116297658630479462422161539981668525877402463920132543278206542883984217364532392317568386839565796435312827910710696157231585944672042813246439) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66af5086672a8d76
  have hBridge52 : q11EdgeS001G021082P05AtanSeries.hi = N3.frac (1212445981475455378917059944139195398449444476580299683775763245962018728258841114570840711153184841298697450513456076319561607411621413542028594791178487706649) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eeea0c0de0e86188
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1212445981459828116297658630479462422161539981668525877402463920132543278206542883984217364532392317568386839565796435312827910710696157231585944672042813246439 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1212445981459828116297658630479462422161539981668525877402463920132543278206542883984217364532392317568386839565796435312827910710696157231585944672042813246439 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanH0) - ((q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanP6) / (13 : Rat))) = q11EdgeS001G021082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1212445981475455378917059944139195398449444476580299683775763245962018728258841114570840711153184841298697450513456076319561607411621413542028594791178487706649 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1212445981475455378917059944139195398449444476580299683775763245962018728258841114570840711153184841298697450513456076319561607411621413542028594791178487706649 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanH0) + ((q11EdgeS001G021082P05AtanDown * q11EdgeS001G021082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G021082P05AtanUp - q11EdgeS001G021082P05AtanDown)) = q11EdgeS001G021082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9627da34687776d6 : q11EdgeS001G021082P05AtanShifted.lo = N3.frac (1212445981459828116297658630479462422161539981668525877402463920132543278206542883984217364532392317568386839565796435312827910710696157231585944672042813246439) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7e2c03908db55d38 : q11EdgeS001G021082P05AtanShifted.hi = N3.frac (1212445981475455378917059944139195398449444476580299683775763245962018728258841114570840711153184841298697450513456076319561607411621413542028594791178487706649) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P05AtanShifted_exact : atanS q11EdgeS001G021082P05AtanReduced = q11EdgeS001G021082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G021082P05AtanReduced q11EdgeS001G021082P05AtanRatio q11EdgeS001G021082P05AtanIndex q11EdgeS001G021082P05AtanSeries q11EdgeS001G021082P05AtanShifted
    q11EdgeS001G021082P05AtanIndex_exact q11EdgeS001G021082P05AtanRatio_exact q11EdgeS001G021082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P05AtanSeries.lo = N3.frac (1212445981459828116297658630479462422161539981668525877402463920132543278206542883984217364532392317568386839565796435312827910710696157231585944672042813246439) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66af5086672a8d76
  have hBridge5 : q11EdgeS001G021082P05AtanSeries.hi = N3.frac (1212445981475455378917059944139195398449444476580299683775763245962018728258841114570840711153184841298697450513456076319561607411621413542028594791178487706649) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eeea0c0de0e86188
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1212445981459828116297658630479462422161539981668525877402463920132543278206542883984217364532392317568386839565796435312827910710696157231585944672042813246439 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1212445981459828116297658630479462422161539981668525877402463920132543278206542883984217364532392317568386839565796435312827910710696157231585944672042813246439 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G021082P05AtanSeries.lo) = N3.frac (1212445981459828116297658630479462422161539981668525877402463920132543278206542883984217364532392317568386839565796435312827910710696157231585944672042813246439) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1212445981475455378917059944139195398449444476580299683775763245962018728258841114570840711153184841298697450513456076319561607411621413542028594791178487706649 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1212445981475455378917059944139195398449444476580299683775763245962018728258841114570840711153184841298697450513456076319561607411621413542028594791178487706649 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G021082P05AtanSeries.hi) = N3.frac (1212445981475455378917059944139195398449444476580299683775763245962018728258841114570840711153184841298697450513456076319561607411621413542028594791178487706649) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G021082P05AtanShifted.lo = N3.frac (1212445981459828116297658630479462422161539981668525877402463920132543278206542883984217364532392317568386839565796435312827910710696157231585944672042813246439) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9627da34687776d6
  have hBridge17 : q11EdgeS001G021082P05AtanShifted.hi = N3.frac (1212445981475455378917059944139195398449444476580299683775763245962018728258841114570840711153184841298697450513456076319561607411621413542028594791178487706649) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e2c03908db55d38
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1212445981459828116297658630479462422161539981668525877402463920132543278206542883984217364532392317568386839565796435312827910710696157231585944672042813246439 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1212445981459828116297658630479462422161539981668525877402463920132543278206542883984217364532392317568386839565796435312827910710696157231585944672042813246439 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G021082P05AtanSeries.lo) = q11EdgeS001G021082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1212445981475455378917059944139195398449444476580299683775763245962018728258841114570840711153184841298697450513456076319561607411621413542028594791178487706649 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1212445981475455378917059944139195398449444476580299683775763245962018728258841114570840711153184841298697450513456076319561607411621413542028594791178487706649 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G021082P05AtanSeries.hi) = q11EdgeS001G021082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G021082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0d7d6de86d6b0cfe : q11EdgeS001G021082P05AtanPositive.lo = N3.frac (491571605447859958814366268628593279388612893705987169625293992775964723155412053361934342917918962315531114663768648309425673233868170197503270244475205839670281795778374923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8ce5a210bb6b3fa0 : q11EdgeS001G021082P05AtanPositive.hi = N3.frac (491571605448158025195921770459306880126120056346754834324932037801266056754261282308995546983300121050472485407547565452787472794361852306318122749090648668152238898153263861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P05AtanPositive_exact : atanP q11EdgeS001G021082P05AtanMagnitude = q11EdgeS001G021082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G021082P05AtanMagnitude q11EdgeS001G021082P05AtanReduced q11EdgeS001G021082P05AtanShifted q11EdgeS001G021082P05AtanPositive
    q11EdgeS001G021082P05AtanReduced_exact q11EdgeS001G021082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P05AtanMagnitude = N3.frac (6116462167084596533) (432397113000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (432397113000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 432397112999999999 rfl
  have hInt7 : (1 : Int) * 432397113000000000 < (6116462167084596533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5684065054084596532 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G021082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G021082P05AtanShifted.lo = N3.frac (1212445981459828116297658630479462422161539981668525877402463920132543278206542883984217364532392317568386839565796435312827910710696157231585944672042813246439) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9627da34687776d6
  have hBridge24 : q11EdgeS001G021082P05AtanShifted.hi = N3.frac (1212445981475455378917059944139195398449444476580299683775763245962018728258841114570840711153184841298697450513456076319561607411621413542028594791178487706649) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e2c03908db55d38
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1212445981475455378917059944139195398449444476580299683775763245962018728258841114570840711153184841298697450513456076319561607411621413542028594791178487706649 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (491571605447859958814366268628593279388612893705987169625293992775964723155412053361934342917918962315531114663768648309425673233868170197503270244475205839670281795778374923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G021082P05AtanShifted.hi) = N3.frac (491571605447859958814366268628593279388612893705987169625293992775964723155412053361934342917918962315531114663768648309425673233868170197503270244475205839670281795778374923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1212445981459828116297658630479462422161539981668525877402463920132543278206542883984217364532392317568386839565796435312827910710696157231585944672042813246439 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (491571605448158025195921770459306880126120056346754834324932037801266056754261282308995546983300121050472485407547565452787472794361852306318122749090648668152238898153263861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G021082P05AtanShifted.lo) = N3.frac (491571605448158025195921770459306880126120056346754834324932037801266056754261282308995546983300121050472485407547565452787472794361852306318122749090648668152238898153263861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G021082P05AtanPositive.lo = N3.frac (491571605447859958814366268628593279388612893705987169625293992775964723155412053361934342917918962315531114663768648309425673233868170197503270244475205839670281795778374923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d7d6de86d6b0cfe
  have hBridge46 : q11EdgeS001G021082P05AtanPositive.hi = N3.frac (491571605448158025195921770459306880126120056346754834324932037801266056754261282308995546983300121050472485407547565452787472794361852306318122749090648668152238898153263861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ce5a210bb6b3fa0
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (491571605447859958814366268628593279388612893705987169625293992775964723155412053361934342917918962315531114663768648309425673233868170197503270244475205839670281795778374923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (491571605447859958814366268628593279388612893705987169625293992775964723155412053361934342917918962315531114663768648309425673233868170197503270244475205839670281795778374923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G021082P05AtanShifted.hi) = q11EdgeS001G021082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (491571605448158025195921770459306880126120056346754834324932037801266056754261282308995546983300121050472485407547565452787472794361852306318122749090648668152238898153263861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (491571605448158025195921770459306880126120056346754834324932037801266056754261282308995546983300121050472485407547565452787472794361852306318122749090648668152238898153263861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G021082P05AtanShifted.lo) = q11EdgeS001G021082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G021082P05AtanValue_exact : atanI q11EdgeS001G021082P05AtanArgument = q11EdgeS001G021082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G021082P05AtanArgument q11EdgeS001G021082P05AtanMagnitude q11EdgeS001G021082P05AtanPositive q11EdgeS001G021082P05AtanValue
    q11EdgeS001G021082P05AtanMagnitude_exact q11EdgeS001G021082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P05AtanArgument = N3.frac (6116462167084596533) (432397113000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (432397113000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 432397112999999999 rfl
  have hInt7 : (0 : Int) * 432397113000000000 ≤ (6116462167084596533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6116462167084596533 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G021082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G021082P05AtanPositive.lo = N3.frac (491571605447859958814366268628593279388612893705987169625293992775964723155412053361934342917918962315531114663768648309425673233868170197503270244475205839670281795778374923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d7d6de86d6b0cfe
  have hBridge10 : q11EdgeS001G021082P05AtanPositive.hi = N3.frac (491571605448158025195921770459306880126120056346754834324932037801266056754261282308995546983300121050472485407547565452787472794361852306318122749090648668152238898153263861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ce5a210bb6b3fa0
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1649509062635 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (491571605447859958814366268628593279388612893705987169625293992775964723155412053361934342917918962315531114663768648309425673233868170197503270244475205839670281795778374923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 213454487289076588448535429511283065447604426187951166313033297550938134401357602931245287606454467841039388815086172519085517441830618509459214997499836408901416527748661248 rfl
  have hInt13 : (491571605447859958814366268628593279388612893705987169625293992775964723155412053361934342917918962315531114663768648309425673233868170197503270244475205839670281795778374923 : Int) * 1099511627776 < ((1649509062635 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 114211912561327212739784859141159609689281442620959619114244168395484858618750320012570048635368538289764368266082590588937129938412509335178970614196701191098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G021082P05AtanPositive.lo) = N3.frac (1649509062635) 1099511627776 := root129_rdn_cert (1649509062635 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1649509062637 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (491571605448158025195921770459306880126120056346754834324932037801266056754261282308995546983300121050472485407547565452787472794361852306318122749090648668152238898153263861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 213515539808064908036674279417494881920348309504241384673204241778831061367012693413176521901058936127296645502281597066112667688494326219897126637065527487319828135344603135 rfl
  have hInt17 : (491571605448158025195921770459306880126120056346754834324932037801266056754261282308995546983300121050472485407547565452787472794361852306318122749090648668152238898153263861 : Int) * 1099511627776 ≤ (1649509062637 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 114150860042338893151646009234947793216537559304669400754073224167591931653095229530638814340764070003507111578887166041909979691748801624741058974631010112680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G021082P05AtanPositive.hi) = N3.frac (1649509062637) 1099511627776 := root129_rup_cert (1649509062637 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G021082P05AtanValue.lo = N3.frac (1649509062635) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G021082P05AtanValue.hi = N3.frac (1649509062637) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1649509062635 : Int) * 1099511627776 = (1649509062635 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G021082P05AtanPositive.lo) = q11EdgeS001G021082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1649509062637 : Int) * 1099511627776 = (1649509062637 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G021082P05AtanPositive.hi) = q11EdgeS001G021082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G021082P05 : EV := ⟨⟨((-393372935255 : Rat) / 549755813888), ((-196686467627 : Rat) / 274877906944)⟩, ⟨((934488702145 : Rat) / 2199023255552), ((934488702147 : Rat) / 2199023255552)⟩, ⟨((1649509062635 : Rat) / 1099511627776), ((1649509062637 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G021082P05AtU_exact : edge q11EdgeS001G021082P05U q11EdgeS001G021082Y = q11EdgeS001G021082P05 := by
  refine q11Edge082_exact q11EdgeS001G021082P05U q11EdgeS001G021082Y q11EdgeS001G021082P05LogArgument q11EdgeS001G021082P05AtanArgument q11EdgeS001G021082P05LogValue q11EdgeS001G021082P05AtanValue q11EdgeS001G021082P05
    q11EdgeS001G021082P05LogArgument_exact q11EdgeS001G021082P05AtanArgument_exact q11EdgeS001G021082P05LogValue_exact q11EdgeS001G021082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P05U = N3.frac (6116462167084596533) (4008913219777022500) := rfl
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
  have hInt17 : 0 < (4008913219777022500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4008913219777022499 rfl
  have hInt18 : (0 : Int) * 4008913219777022500 ≤ (6116462167084596533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6116462167084596533 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G021082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1603565287910809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1603565287910808 rfl
  have hInt22 : (0 : Int) * 1603565287910809 ≤ (172958845200000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172958845200000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G021082P05LogValue.lo = N3.frac (934488702145) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G021082P05LogValue.hi = N3.frac (934488702147) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (934488702145 : Int) * (2199023255552 : Int) = (934488702145 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P05LogValue.lo) = N3.frac (934488702145) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (934488702147 : Int) * (2199023255552 : Int) = (934488702147 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P05LogValue.hi) = N3.frac (934488702147) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G021082P05AtanValue.lo = N3.frac (1649509062635) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G021082P05AtanValue.hi = N3.frac (1649509062637) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((934488702145 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1264534553407 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1264534553407) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4008913219777022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (8815693399779518489475153920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6116462167084596533 : Int) * (-1264534553407 : Int) * (8815693399779518489475153920000 : Int) = (-7734477754885131692045935537931 : Int) * 4008913219777022500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P05LogValue.lo) - (1 : Rat))) = N3.frac (-7734477754885131692045935537931) (8815693399779518489475153920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13774520937155497639804928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (172958845200000 : Int) * (1649509062635 : Int) * (13774520937155497639804928 : Int) = (2228884239220969289859375 : Int) * 1603565287910809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G021082Y * q11EdgeS001G021082P05AtanValue.lo) = N3.frac (2228884239220969289859375) (13774520937155497639804928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8815693399779518489475153920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13774520937155497639804928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (8815693399779518489475153920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7734477754885131692045935537931 : Int) * 13774520937155497639804928 + (2228884239220969289859375 : Int) * 8815693399779518489475153920000) * (8815693399779518489475153920000 : Int) = (-6307991841783711346535935537931 : Int) * 8815693399779518489475153920000 * 13774520937155497639804928 := rfl
  have hBridge57 : ((q11EdgeS001G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P05AtanValue.lo)) = N3.frac (-6307991841783711346535935537931) (8815693399779518489475153920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((934488702147 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1264534553405 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1264534553405) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4008913219777022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1763138679955903697895030784000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6116462167084596533 : Int) * (-1264534553405 : Int) * (1763138679955903697895030784000 : Int) = (-1546895550974579753542353268973 : Int) * 4008913219777022500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P05LogValue.hi) - (1 : Rat))) = N3.frac (-1546895550974579753542353268973) (1763138679955903697895030784000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13774520937155497639804928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (172958845200000 : Int) * (1649509062637 : Int) * (13774520937155497639804928 : Int) = (2228884239223671771815625 : Int) * 1603565287910809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G021082Y * q11EdgeS001G021082P05AtanValue.hi) = N3.frac (2228884239223671771815625) (13774520937155497639804928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1763138679955903697895030784000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13774520937155497639804928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1763138679955903697895030784000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1546895550974579753542353268973 : Int) * 13774520937155497639804928 + (2228884239223671771815625 : Int) * 1763138679955903697895030784000) * (1763138679955903697895030784000 : Int) = (-1261598368353949766749953268973 : Int) * 1763138679955903697895030784000 * 13774520937155497639804928 := rfl
  have hBridge77 : ((q11EdgeS001G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P05AtanValue.hi)) = N3.frac (-1261598368353949766749953268973) (1763138679955903697895030784000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8815693399779518489475153920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-786745870510 : Int) * 8815693399779518489475153920000 ≤ (-6307991841783711346535935537931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1462002118522941617118898028544 rfl
  have hInt80 : (-6307991841783711346535935537931 : Int) * 1099511627776 < ((-786745870510 : Int)+1) * 8815693399779518489475153920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7353691281256576872356255891455 rfl
  have hBridge81 : (rdn ((q11EdgeS001G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P05AtanValue.lo))) = N3.frac (-786745870510) 1099511627776 := root129_rdn_cert (-786745870510 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1763138679955903697895030784000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-786745870508 : Int)-1) * 1763138679955903697895030784000 < (-1261598368353949766749953268973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1599650776021505122997163261951 rfl
  have hInt84 : (-1261598368353949766749953268973 : Int) * 1099511627776 ≤ (-786745870508 : Int) * 1763138679955903697895030784000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 163487903934398574897867522048 rfl
  have hBridge85 : (rup ((q11EdgeS001G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P05AtanValue.hi))) = N3.frac (-786745870508) 1099511627776 := root129_rup_cert (-786745870508 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G021082P05.g.lo = N3.frac (-393372935255) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-786745870510 : Int) * 549755813888 = (-393372935255 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P05AtanValue.lo))) = q11EdgeS001G021082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G021082P05.g.hi = N3.frac (-196686467627) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-786745870508 : Int) * 274877906944 = (-196686467627 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P05AtanValue.hi))) = q11EdgeS001G021082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G021082P05.l.lo = N3.frac (934488702145) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (934488702145 : Int) * 2199023255552 = (934488702145 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P05LogValue.lo) = q11EdgeS001G021082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G021082P05.l.hi = N3.frac (934488702147) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (934488702147 : Int) * 2199023255552 = (934488702147 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P05LogValue.hi) = q11EdgeS001G021082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G021082P05.a.lo = N3.frac (1649509062635) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1649509062635 : Int) * 1099511627776 = (1649509062635 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G021082P05AtanValue.lo = q11EdgeS001G021082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G021082P05.a.hi = N3.frac (1649509062637) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1649509062637 : Int) * 1099511627776 = (1649509062637 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G021082P05AtanValue.hi = q11EdgeS001G021082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G021082P05_exact : edge (q11EdgeS001G021082X - pinnedEdge 5) q11EdgeS001G021082Y = q11EdgeS001G021082P05 := by
  rw [q11EdgeS001G021082P05U_exact]
  exact q11EdgeS001G021082P05AtU_exact

end Li2Lean.P0.Q11Data
end
