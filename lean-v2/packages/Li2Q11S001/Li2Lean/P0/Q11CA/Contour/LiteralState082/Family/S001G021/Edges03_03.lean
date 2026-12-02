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
def q11EdgeS001G021082P03U : Rat := ((3559345236014426079 : Rat) / 2004456609888511250)
def q11EdgeS001G021082P03LogArgument : Rat := ((12715680324971274179375827399755314241 : Rat) / 4017846300925743376256154741376562500)
def q11EdgeS001G021082P03AtanArgument : Rat := ((1186448412004808693 : Rat) / 72066185500000000)
theorem q11EdgeS001G021082P03U_exact : q11EdgeS001G021082X - pinnedEdge 3 = q11EdgeS001G021082P03U := by
  have hBridge1 : q11EdgeS001G021082X = N3.frac (19248522468778982441) (8017826439554045000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2004456609888511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19248522468778982441 : Int) * 32 - (20 : Int) * 8017826439554045000) * (2004456609888511250 : Int) = (3559345236014426079 : Int) * 8017826439554045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G021082X - pinnedEdge 3) = N3.frac (3559345236014426079) (2004456609888511250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G021082P03U = N3.frac (3559345236014426079) (2004456609888511250) := rfl
  have hInt9 : (2004456609888511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2004456609888511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3559345236014426079 : Int) * 2004456609888511250 = (3559345236014426079 : Int) * 2004456609888511250 := rfl
  have hBridge12 : (q11EdgeS001G021082X - pinnedEdge 3) = q11EdgeS001G021082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G021082P03LogArgument_exact : q11EdgeS001G021082P03U ^ 2 + q11EdgeS001G021082Y ^ 2 = q11EdgeS001G021082P03LogArgument := by
  have hBridge1 : q11EdgeS001G021082P03U = N3.frac (3559345236014426079) (2004456609888511250) := rfl
  have hInt2 : (2004456609888511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2004456609888511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4017846300925743376256154741376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3559345236014426079 : Int) * (3559345236014426079 : Int) * (4017846300925743376256154741376562500 : Int) = (12668938509138590487125827399755314241 : Int) * 2004456609888511250 * 2004456609888511250 := rfl
  have hBridge6 : (q11EdgeS001G021082P03U * q11EdgeS001G021082P03U) = N3.frac (12668938509138590487125827399755314241) (4017846300925743376256154741376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P03U ^ 2) = (q11EdgeS001G021082P03U * q11EdgeS001G021082P03U) := pow_two q11EdgeS001G021082P03U
  have hBridge8 : (q11EdgeS001G021082P03U ^ 2) = N3.frac (12668938509138590487125827399755314241) (4017846300925743376256154741376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
  have hInt10 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2571421632592475760803939034481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (172958845200000 : Int) * (172958845200000 : Int) * (2571421632592475760803939034481 : Int) = (29914762132917563040000000000 : Int) * 1603565287910809 * 1603565287910809 := rfl
  have hBridge14 : (q11EdgeS001G021082Y * q11EdgeS001G021082Y) = N3.frac (29914762132917563040000000000) (2571421632592475760803939034481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G021082Y ^ 2) = (q11EdgeS001G021082Y * q11EdgeS001G021082Y) := pow_two q11EdgeS001G021082Y
  have hBridge16 : (q11EdgeS001G021082Y ^ 2) = N3.frac (29914762132917563040000000000) (2571421632592475760803939034481) := hBridge15.trans hBridge14
  have hInt17 : (4017846300925743376256154741376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2571421632592475760803939034481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4017846300925743376256154741376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((12668938509138590487125827399755314241 : Int) * 2571421632592475760803939034481 + (29914762132917563040000000000 : Int) * 4017846300925743376256154741376562500) * (4017846300925743376256154741376562500 : Int) = (12715680324971274179375827399755314241 : Int) * 4017846300925743376256154741376562500 * 2571421632592475760803939034481 := rfl
  have hBridge21 : ((q11EdgeS001G021082P03U ^ 2) + (q11EdgeS001G021082Y ^ 2)) = N3.frac (12715680324971274179375827399755314241) (4017846300925743376256154741376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G021082P03LogArgument = N3.frac (12715680324971274179375827399755314241) (4017846300925743376256154741376562500) := rfl
  have hInt23 : (4017846300925743376256154741376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4017846300925743376256154741376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12715680324971274179375827399755314241 : Int) * 4017846300925743376256154741376562500 = (12715680324971274179375827399755314241 : Int) * 4017846300925743376256154741376562500 := rfl
  have hBridge26 : ((q11EdgeS001G021082P03U ^ 2) + (q11EdgeS001G021082Y ^ 2)) = q11EdgeS001G021082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G021082P03AtanArgument_exact : q11EdgeS001G021082P03U / q11EdgeS001G021082Y = q11EdgeS001G021082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G021082P03U = N3.frac (3559345236014426079) (2004456609888511250) := rfl
  have hBridge2 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
  have hInt3 : (2004456609888511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (72066185500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (172958845200000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3559345236014426079 : Int) * 1603565287910809 * (72066185500000000 : Int) = (1186448412004808693 : Int) * 2004456609888511250 * (172958845200000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G021082P03U / q11EdgeS001G021082Y) = N3.frac (1186448412004808693) (72066185500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G021082P03AtanArgument = N3.frac (1186448412004808693) (72066185500000000) := rfl
  have hInt10 : (72066185500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (72066185500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1186448412004808693 : Int) * 72066185500000000 = (1186448412004808693 : Int) * 72066185500000000 := rfl
  have hBridge13 : (q11EdgeS001G021082P03U / q11EdgeS001G021082Y) = q11EdgeS001G021082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G021082P03LogK : Int := 2
def q11EdgeS001G021082P03LogDown : Rat := ((217483405991 : Rat) / 274877906944)
def q11EdgeS001G021082P03LogUp : Rat := ((869933623965 : Rat) / 1099511627776)
def q11EdgeS001G021082P03LogY : Rat := ((-57394500953 : Rat) / 492361312935)
theorem q11EdgeS001G021082P03LogK_exact : logRed q11EdgeS001G021082P03LogArgument = q11EdgeS001G021082P03LogK := by
  have hBridge1 : q11EdgeS001G021082P03LogArgument = N3.frac (12715680324971274179375827399755314241) (4017846300925743376256154741376562500) := rfl
  have hInt2 : (4017846300925743376256154741376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (934815763566691178661666482390049361 : Int) * 12715680324971274179375827399755314241 + (-2958505010388067129131083781655979876 : Int) * 4017846300925743376256154741376562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G021082P03LogArgument.num = (12715680324971274179375827399755314241 : Int) ∧ q11EdgeS001G021082P03LogArgument.den = (4017846300925743376256154741376562500 : Nat) := N3.canonical hInt2 (934815763566691178661666482390049361) (-2958505010388067129131083781655979876) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 123 ≤ 12715680324971274179375827399755314241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (12715680324971274179375827399755314241 : Nat) < 2 ^ (123 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 12715680324971274179375827399755314241 = 123 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 121 ≤ 4017846300925743376256154741376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (4017846300925743376256154741376562500 : Nat) < 2 ^ (121 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 4017846300925743376256154741376562500 = 121 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (4017846300925743376256154741376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16071385203702973505024618965506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12715680324971274179375827399755314241 : Int) * 1 * (16071385203702973505024618965506250000 : Int) = (12715680324971274179375827399755314241 : Int) * 4017846300925743376256154741376562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G021082P03LogArgument / pow2z (2 : Int)) = N3.frac (12715680324971274179375827399755314241) (16071385203702973505024618965506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (16071385203702973505024618965506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16071385203702973505024618965506249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (12715680324971274179375827399755314241 : Int) * 3 ≤ (4 : Int) * 16071385203702973505024618965506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26138499839898071481970993662759057277 rfl
  have hBridge42 : (q11EdgeS001G021082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (16071385203702973505024618965506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16071385203702973505024618965506249999 rfl
  have hInt45 : (2 : Int) * 16071385203702973505024618965506250000 ≤ (12715680324971274179375827399755314241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6004270567507875528078244268253442723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G021082P03LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (123 : Int) - 121 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G021082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G021082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 12715680324971274179375827399755314241 : Int) - (Nat.log2 4017846300925743376256154741376562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G021082P03LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G021082P03LogDown_exact : rdn (q11EdgeS001G021082P03LogArgument / pow2z q11EdgeS001G021082P03LogK) = q11EdgeS001G021082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G021082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G021082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G021082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P03LogArgument = N3.frac (12715680324971274179375827399755314241) (4017846300925743376256154741376562500) := rfl
  have hInt10 : (4017846300925743376256154741376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16071385203702973505024618965506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12715680324971274179375827399755314241 : Int) * 1 * (16071385203702973505024618965506250000 : Int) = (12715680324971274179375827399755314241 : Int) * 4017846300925743376256154741376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P03LogArgument / pow2z q11EdgeS001G021082P03LogK) = N3.frac (12715680324971274179375827399755314241) (16071385203702973505024618965506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (16071385203702973505024618965506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (869933623964 : Int) * 16071385203702973505024618965506250000 ≤ (12715680324971274179375827399755314241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9686239937572652270690250836528958016 rfl
  have hInt18 : (12715680324971274179375827399755314241 : Int) * 1099511627776 < ((869933623964 : Int)+1) * 16071385203702973505024618965506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6385145266130321234334368128977291983 rfl
  have hBridge19 : (rdn (q11EdgeS001G021082P03LogArgument / pow2z q11EdgeS001G021082P03LogK)) = N3.frac (869933623964) 1099511627776 := root129_rdn_cert (869933623964 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G021082P03LogDown = N3.frac (217483405991) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (869933623964 : Int) * 274877906944 = (217483405991 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G021082P03LogArgument / pow2z q11EdgeS001G021082P03LogK)) = q11EdgeS001G021082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G021082P03LogUp_exact : rup (q11EdgeS001G021082P03LogArgument / pow2z q11EdgeS001G021082P03LogK) = q11EdgeS001G021082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G021082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G021082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G021082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P03LogArgument = N3.frac (12715680324971274179375827399755314241) (4017846300925743376256154741376562500) := rfl
  have hInt10 : (4017846300925743376256154741376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16071385203702973505024618965506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12715680324971274179375827399755314241 : Int) * 1 * (16071385203702973505024618965506250000 : Int) = (12715680324971274179375827399755314241 : Int) * 4017846300925743376256154741376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P03LogArgument / pow2z q11EdgeS001G021082P03LogK) = N3.frac (12715680324971274179375827399755314241) (16071385203702973505024618965506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (16071385203702973505024618965506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((869933623965 : Int)-1) * 16071385203702973505024618965506250000 < (12715680324971274179375827399755314241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9686239937572652270690250836528958015 rfl
  have hInt18 : (12715680324971274179375827399755314241 : Int) * 1099511627776 ≤ (869933623965 : Int) * 16071385203702973505024618965506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6385145266130321234334368128977291984 rfl
  have hBridge19 : (rup (q11EdgeS001G021082P03LogArgument / pow2z q11EdgeS001G021082P03LogK)) = N3.frac (869933623965) 1099511627776 := root129_rup_cert (869933623965 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G021082P03LogUp = N3.frac (869933623965) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (869933623965 : Int) * 1099511627776 = (869933623965 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G021082P03LogArgument / pow2z q11EdgeS001G021082P03LogK)) = q11EdgeS001G021082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G021082P03LogY_exact : logCoordinate q11EdgeS001G021082P03LogDown = q11EdgeS001G021082P03LogY := by
  have hBridge1 : q11EdgeS001G021082P03LogDown = N3.frac (217483405991) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((217483405991 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-57394500953 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G021082P03LogDown - (1 : Rat)) = N3.frac (-57394500953) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((217483405991 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (492361312935 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G021082P03LogDown + (1 : Rat)) = N3.frac (492361312935) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (492361312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (492361312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-57394500953 : Int) * 274877906944 * (492361312935 : Int) = (-57394500953 : Int) * 274877906944 * (492361312935 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G021082P03LogDown - (1 : Rat)) / (q11EdgeS001G021082P03LogDown + (1 : Rat))) = N3.frac (-57394500953) (492361312935) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G021082P03LogDown = ((q11EdgeS001G021082P03LogDown - (1 : Rat)) / (q11EdgeS001G021082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G021082P03LogDown = N3.frac (-57394500953) (492361312935) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G021082P03LogY = N3.frac (-57394500953) (492361312935) := rfl
  have hInt23 : (492361312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (492361312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-57394500953 : Int) * 492361312935 = (-57394500953 : Int) * 492361312935 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G021082P03LogDown = q11EdgeS001G021082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G021082P03LogH0 : Rat := ((21586762059916454190696520914643036504966766559757691446464741924831246545198366267083272498506111516919911633489120756 : Rat) / 21488627697494416842580146186320228741464137903054896428656765708206869972972354091473121235170819093718215906162109375)
def q11EdgeS001G021082P03LogH1 : Rat := ((29790688275481691924828010104281581438274123514252568664878098017644940447032047822168012037509 : Rat) / 88642263907547714432524095737771580624261146718225644403654501633488524519971460975359155859375)
def q11EdgeS001G021082P03LogH2 : Rat := ((73848653830112085151359510491507394920561717907058061261137141670684576 : Rat) / 365656246702599735223652282016627818280268365400457288549972724753609375)
def q11EdgeS001G021082P03LogH3 : Rat := ((217782772409097360227799948283114921113428616989 : Rat) / 1508360514032943210032114334719623016290491999375)
def q11EdgeS001G021082P03LogH4 : Rat := ((99861609106764527504828 : Rat) / 888872095741948993818825)
def q11EdgeS001G021082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G021082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G021082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G021082P03LogP1 : Rat := ((3294128739643917908209 : Rat) / 242419662475076998314225)
def q11EdgeS001G021082P03LogP2 : Rat := ((10851284153348027095390692109414254149587681 : Rat) / 58767292754530254936316142911154143491837350625)
def q11EdgeS001G021082P03LogP3 : Rat := ((35745526991586355317282504501963055619109573270714656729355173329 : Rat) / 14246347274127262411311127870777707205724741509108725527921015250140625)
def q11EdgeS001G021082P03LogP4 : Rat := ((117750367776702009219176396120304158236380959009542337668333821641069070786422306957761 : Rat) / 3453594697696664198669769963809282361984200521489310820921603959746306150128758219819187890625)
def q11EdgeS001G021082P03LogP5 : Rat := ((387884870596875193717546312151481527467239509110129355438362566655363229611023144007520571688516569638160049 : Rat) / 837219260941340915944681020246242678238862515703437523194419443176891037908013795771680048123538406248761658681640625)
def q11EdgeS001G021082P03LogP6 : Rat := ((1277742699906228673721820079452104300758115691462938468238850567488511005298376954091533738950461408208963265120188509775632942241 : Rat) / 202958410655033280088946102336771549307519392265371353075631852497842946763565318257009687062692400342225811516147671645460348039082275390625)
theorem q11EdgeS001G021082P03LogH6_exact : hsum (q11EdgeS001G021082P03LogY ^ 2) 6 0 = q11EdgeS001G021082P03LogH6 := by
  have hBridge1 : q11EdgeS001G021082P03LogY = N3.frac (-57394500953) (492361312935) := rfl
  have hInt2 : (492361312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492361312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242419662475076998314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57394500953 : Int) * (-57394500953 : Int) * (242419662475076998314225 : Int) = (3294128739643917908209 : Int) * 492361312935 * 492361312935 := rfl
  have hBridge6 : (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogY) = N3.frac (3294128739643917908209) (242419662475076998314225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P03LogY ^ 2) = (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogY) := pow_two q11EdgeS001G021082P03LogY
  have hBridge8 : (q11EdgeS001G021082P03LogY ^ 2) = N3.frac (3294128739643917908209) (242419662475076998314225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G021082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G021082P03LogH5_exact : hsum (q11EdgeS001G021082P03LogY ^ 2) 5 1 = q11EdgeS001G021082P03LogH5 := by
  have hBridge1 : q11EdgeS001G021082P03LogY = N3.frac (-57394500953) (492361312935) := rfl
  have hInt2 : (492361312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492361312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242419662475076998314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57394500953 : Int) * (-57394500953 : Int) * (242419662475076998314225 : Int) = (3294128739643917908209 : Int) * 492361312935 * 492361312935 := rfl
  have hBridge6 : (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogY) = N3.frac (3294128739643917908209) (242419662475076998314225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P03LogY ^ 2) = (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogY) := pow_two q11EdgeS001G021082P03LogY
  have hBridge8 : (q11EdgeS001G021082P03LogY ^ 2) = N3.frac (3294128739643917908209) (242419662475076998314225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (242419662475076998314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3294128739643917908209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 242419662475076998314225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G021082P03LogY ^ 2) * q11EdgeS001G021082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G021082P03LogY ^ 2) * q11EdgeS001G021082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G021082P03LogY ^ 2) * q11EdgeS001G021082P03LogH6)) = q11EdgeS001G021082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P03LogY ^ 2) 5 0 q11EdgeS001G021082P03LogH6 q11EdgeS001G021082P03LogH5 q11EdgeS001G021082P03LogH6_exact hBridge32
theorem q11EdgeS001G021082P03LogH4_exact : hsum (q11EdgeS001G021082P03LogY ^ 2) 4 2 = q11EdgeS001G021082P03LogH4 := by
  have hBridge1 : q11EdgeS001G021082P03LogY = N3.frac (-57394500953) (492361312935) := rfl
  have hInt2 : (492361312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492361312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242419662475076998314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57394500953 : Int) * (-57394500953 : Int) * (242419662475076998314225 : Int) = (3294128739643917908209 : Int) * 492361312935 * 492361312935 := rfl
  have hBridge6 : (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogY) = N3.frac (3294128739643917908209) (242419662475076998314225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P03LogY ^ 2) = (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogY) := pow_two q11EdgeS001G021082P03LogY
  have hBridge8 : (q11EdgeS001G021082P03LogY ^ 2) = N3.frac (3294128739643917908209) (242419662475076998314225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P03LogH4 = N3.frac (99861609106764527504828) (888872095741948993818825) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (242419662475076998314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2666616287225846981456475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3294128739643917908209 : Int) * (1 : Int) * (2666616287225846981456475 : Int) = (3294128739643917908209 : Int) * 242419662475076998314225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G021082P03LogY ^ 2) * q11EdgeS001G021082P03LogH5) = N3.frac (3294128739643917908209) (2666616287225846981456475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2666616287225846981456475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (888872095741948993818825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2666616287225846981456475 + (3294128739643917908209 : Int) * 9) * (888872095741948993818825 : Int) = (99861609106764527504828 : Int) * 9 * 2666616287225846981456475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G021082P03LogY ^ 2) * q11EdgeS001G021082P03LogH5)) = N3.frac (99861609106764527504828) (888872095741948993818825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (888872095741948993818825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (888872095741948993818825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99861609106764527504828 : Int) * 888872095741948993818825 = (99861609106764527504828 : Int) * 888872095741948993818825 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G021082P03LogY ^ 2) * q11EdgeS001G021082P03LogH5)) = q11EdgeS001G021082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P03LogY ^ 2) 4 1 q11EdgeS001G021082P03LogH5 q11EdgeS001G021082P03LogH4 q11EdgeS001G021082P03LogH5_exact hBridge32
theorem q11EdgeS001G021082P03LogH3_exact : hsum (q11EdgeS001G021082P03LogY ^ 2) 3 3 = q11EdgeS001G021082P03LogH3 := by
  have hBridge1 : q11EdgeS001G021082P03LogY = N3.frac (-57394500953) (492361312935) := rfl
  have hInt2 : (492361312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492361312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242419662475076998314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57394500953 : Int) * (-57394500953 : Int) * (242419662475076998314225 : Int) = (3294128739643917908209 : Int) * 492361312935 * 492361312935 := rfl
  have hBridge6 : (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogY) = N3.frac (3294128739643917908209) (242419662475076998314225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P03LogY ^ 2) = (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogY) := pow_two q11EdgeS001G021082P03LogY
  have hBridge8 : (q11EdgeS001G021082P03LogY ^ 2) = N3.frac (3294128739643917908209) (242419662475076998314225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P03LogH3 = N3.frac (217782772409097360227799948283114921113428616989) (1508360514032943210032114334719623016290491999375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P03LogH4 = N3.frac (99861609106764527504828) (888872095741948993818825) := rfl
  have hInt19 : (242419662475076998314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (888872095741948993818825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (215480073433277601433159190674231859470070285625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3294128739643917908209 : Int) * (99861609106764527504828 : Int) * (215480073433277601433159190674231859470070285625 : Int) = (328956996545679827805822515554723091908333052 : Int) * 242419662475076998314225 * 888872095741948993818825 := rfl
  have hBridge23 : ((q11EdgeS001G021082P03LogY ^ 2) * q11EdgeS001G021082P03LogH4) = N3.frac (328956996545679827805822515554723091908333052) (215480073433277601433159190674231859470070285625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (215480073433277601433159190674231859470070285625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1508360514032943210032114334719623016290491999375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 215480073433277601433159190674231859470070285625 + (328956996545679827805822515554723091908333052 : Int) * 7) * (1508360514032943210032114334719623016290491999375 : Int) = (217782772409097360227799948283114921113428616989 : Int) * 7 * 215480073433277601433159190674231859470070285625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G021082P03LogY ^ 2) * q11EdgeS001G021082P03LogH4)) = N3.frac (217782772409097360227799948283114921113428616989) (1508360514032943210032114334719623016290491999375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1508360514032943210032114334719623016290491999375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1508360514032943210032114334719623016290491999375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (217782772409097360227799948283114921113428616989 : Int) * 1508360514032943210032114334719623016290491999375 = (217782772409097360227799948283114921113428616989 : Int) * 1508360514032943210032114334719623016290491999375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G021082P03LogY ^ 2) * q11EdgeS001G021082P03LogH4)) = q11EdgeS001G021082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P03LogY ^ 2) 3 2 q11EdgeS001G021082P03LogH4 q11EdgeS001G021082P03LogH3 q11EdgeS001G021082P03LogH4_exact hBridge32
theorem q11EdgeS001G021082P03LogH2_exact : hsum (q11EdgeS001G021082P03LogY ^ 2) 2 4 = q11EdgeS001G021082P03LogH2 := by
  have hBridge1 : q11EdgeS001G021082P03LogY = N3.frac (-57394500953) (492361312935) := rfl
  have hInt2 : (492361312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492361312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242419662475076998314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57394500953 : Int) * (-57394500953 : Int) * (242419662475076998314225 : Int) = (3294128739643917908209 : Int) * 492361312935 * 492361312935 := rfl
  have hBridge6 : (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogY) = N3.frac (3294128739643917908209) (242419662475076998314225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P03LogY ^ 2) = (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogY) := pow_two q11EdgeS001G021082P03LogY
  have hBridge8 : (q11EdgeS001G021082P03LogY ^ 2) = N3.frac (3294128739643917908209) (242419662475076998314225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P03LogH2 = N3.frac (73848653830112085151359510491507394920561717907058061261137141670684576) (365656246702599735223652282016627818280268365400457288549972724753609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P03LogH3 = N3.frac (217782772409097360227799948283114921113428616989) (1508360514032943210032114334719623016290491999375) := rfl
  have hInt19 : (242419662475076998314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1508360514032943210032114334719623016290491999375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (365656246702599735223652282016627818280268365400457288549972724753609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3294128739643917908209 : Int) * (217782772409097360227799948283114921113428616989 : Int) * (365656246702599735223652282016627818280268365400457288549972724753609375 : Int) = (717404489592138106629054088181831264508044826966603551142596719962701 : Int) * 242419662475076998314225 * 1508360514032943210032114334719623016290491999375 := rfl
  have hBridge23 : ((q11EdgeS001G021082P03LogY ^ 2) * q11EdgeS001G021082P03LogH3) = N3.frac (717404489592138106629054088181831264508044826966603551142596719962701) (365656246702599735223652282016627818280268365400457288549972724753609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (365656246702599735223652282016627818280268365400457288549972724753609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (365656246702599735223652282016627818280268365400457288549972724753609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 365656246702599735223652282016627818280268365400457288549972724753609375 + (717404489592138106629054088181831264508044826966603551142596719962701 : Int) * 5) * (365656246702599735223652282016627818280268365400457288549972724753609375 : Int) = (73848653830112085151359510491507394920561717907058061261137141670684576 : Int) * 5 * 365656246702599735223652282016627818280268365400457288549972724753609375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G021082P03LogY ^ 2) * q11EdgeS001G021082P03LogH3)) = N3.frac (73848653830112085151359510491507394920561717907058061261137141670684576) (365656246702599735223652282016627818280268365400457288549972724753609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (365656246702599735223652282016627818280268365400457288549972724753609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (365656246702599735223652282016627818280268365400457288549972724753609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73848653830112085151359510491507394920561717907058061261137141670684576 : Int) * 365656246702599735223652282016627818280268365400457288549972724753609375 = (73848653830112085151359510491507394920561717907058061261137141670684576 : Int) * 365656246702599735223652282016627818280268365400457288549972724753609375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G021082P03LogY ^ 2) * q11EdgeS001G021082P03LogH3)) = q11EdgeS001G021082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P03LogY ^ 2) 2 3 q11EdgeS001G021082P03LogH3 q11EdgeS001G021082P03LogH2 q11EdgeS001G021082P03LogH3_exact hBridge32
theorem q11EdgeS001G021082P03LogH1_exact : hsum (q11EdgeS001G021082P03LogY ^ 2) 1 5 = q11EdgeS001G021082P03LogH1 := by
  have hBridge1 : q11EdgeS001G021082P03LogY = N3.frac (-57394500953) (492361312935) := rfl
  have hInt2 : (492361312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492361312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242419662475076998314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57394500953 : Int) * (-57394500953 : Int) * (242419662475076998314225 : Int) = (3294128739643917908209 : Int) * 492361312935 * 492361312935 := rfl
  have hBridge6 : (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogY) = N3.frac (3294128739643917908209) (242419662475076998314225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P03LogY ^ 2) = (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogY) := pow_two q11EdgeS001G021082P03LogY
  have hBridge8 : (q11EdgeS001G021082P03LogY ^ 2) = N3.frac (3294128739643917908209) (242419662475076998314225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P03LogH1 = N3.frac (29790688275481691924828010104281581438274123514252568664878098017644940447032047822168012037509) (88642263907547714432524095737771580624261146718225644403654501633488524519971460975359155859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P03LogH2 = N3.frac (73848653830112085151359510491507394920561717907058061261137141670684576) (365656246702599735223652282016627818280268365400457288549972724753609375) := rfl
  have hInt19 : (242419662475076998314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (365656246702599735223652282016627818280268365400457288549972724753609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (88642263907547714432524095737771580624261146718225644403654501633488524519971460975359155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3294128739643917908209 : Int) * (73848653830112085151359510491507394920561717907058061261137141670684576 : Int) * (88642263907547714432524095737771580624261146718225644403654501633488524519971460975359155859375 : Int) = (243266972965787113986644858357721230187074608177353863659930806482098940374894163714960084384 : Int) * 242419662475076998314225 * 365656246702599735223652282016627818280268365400457288549972724753609375 := rfl
  have hBridge23 : ((q11EdgeS001G021082P03LogY ^ 2) * q11EdgeS001G021082P03LogH2) = N3.frac (243266972965787113986644858357721230187074608177353863659930806482098940374894163714960084384) (88642263907547714432524095737771580624261146718225644403654501633488524519971460975359155859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88642263907547714432524095737771580624261146718225644403654501633488524519971460975359155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88642263907547714432524095737771580624261146718225644403654501633488524519971460975359155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 88642263907547714432524095737771580624261146718225644403654501633488524519971460975359155859375 + (243266972965787113986644858357721230187074608177353863659930806482098940374894163714960084384 : Int) * 3) * (88642263907547714432524095737771580624261146718225644403654501633488524519971460975359155859375 : Int) = (29790688275481691924828010104281581438274123514252568664878098017644940447032047822168012037509 : Int) * 3 * 88642263907547714432524095737771580624261146718225644403654501633488524519971460975359155859375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G021082P03LogY ^ 2) * q11EdgeS001G021082P03LogH2)) = N3.frac (29790688275481691924828010104281581438274123514252568664878098017644940447032047822168012037509) (88642263907547714432524095737771580624261146718225644403654501633488524519971460975359155859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88642263907547714432524095737771580624261146718225644403654501633488524519971460975359155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88642263907547714432524095737771580624261146718225644403654501633488524519971460975359155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29790688275481691924828010104281581438274123514252568664878098017644940447032047822168012037509 : Int) * 88642263907547714432524095737771580624261146718225644403654501633488524519971460975359155859375 = (29790688275481691924828010104281581438274123514252568664878098017644940447032047822168012037509 : Int) * 88642263907547714432524095737771580624261146718225644403654501633488524519971460975359155859375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G021082P03LogY ^ 2) * q11EdgeS001G021082P03LogH2)) = q11EdgeS001G021082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P03LogY ^ 2) 1 4 q11EdgeS001G021082P03LogH2 q11EdgeS001G021082P03LogH1 q11EdgeS001G021082P03LogH2_exact hBridge32
theorem q11EdgeS001G021082P03LogH0_exact : hsum (q11EdgeS001G021082P03LogY ^ 2) 0 6 = q11EdgeS001G021082P03LogH0 := by
  have hBridge1 : q11EdgeS001G021082P03LogY = N3.frac (-57394500953) (492361312935) := rfl
  have hInt2 : (492361312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492361312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242419662475076998314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57394500953 : Int) * (-57394500953 : Int) * (242419662475076998314225 : Int) = (3294128739643917908209 : Int) * 492361312935 * 492361312935 := rfl
  have hBridge6 : (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogY) = N3.frac (3294128739643917908209) (242419662475076998314225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P03LogY ^ 2) = (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogY) := pow_two q11EdgeS001G021082P03LogY
  have hBridge8 : (q11EdgeS001G021082P03LogY ^ 2) = N3.frac (3294128739643917908209) (242419662475076998314225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P03LogH0 = N3.frac (21586762059916454190696520914643036504966766559757691446464741924831246545198366267083272498506111516919911633489120756) (21488627697494416842580146186320228741464137903054896428656765708206869972972354091473121235170819093718215906162109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P03LogH1 = N3.frac (29790688275481691924828010104281581438274123514252568664878098017644940447032047822168012037509) (88642263907547714432524095737771580624261146718225644403654501633488524519971460975359155859375) := rfl
  have hInt19 : (242419662475076998314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88642263907547714432524095737771580624261146718225644403654501633488524519971460975359155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21488627697494416842580146186320228741464137903054896428656765708206869972972354091473121235170819093718215906162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3294128739643917908209 : Int) * (29790688275481691924828010104281581438274123514252568664878098017644940447032047822168012037509 : Int) * (21488627697494416842580146186320228741464137903054896428656765708206869972972354091473121235170819093718215906162109375 : Int) = (98134362422037348116374728322807763502628656702795017807976216624376572226012175610151263335292423201695727327011381 : Int) * 242419662475076998314225 * 88642263907547714432524095737771580624261146718225644403654501633488524519971460975359155859375 := rfl
  have hBridge23 : ((q11EdgeS001G021082P03LogY ^ 2) * q11EdgeS001G021082P03LogH1) = N3.frac (98134362422037348116374728322807763502628656702795017807976216624376572226012175610151263335292423201695727327011381) (21488627697494416842580146186320228741464137903054896428656765708206869972972354091473121235170819093718215906162109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21488627697494416842580146186320228741464137903054896428656765708206869972972354091473121235170819093718215906162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21488627697494416842580146186320228741464137903054896428656765708206869972972354091473121235170819093718215906162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21488627697494416842580146186320228741464137903054896428656765708206869972972354091473121235170819093718215906162109375 + (98134362422037348116374728322807763502628656702795017807976216624376572226012175610151263335292423201695727327011381 : Int) * 1) * (21488627697494416842580146186320228741464137903054896428656765708206869972972354091473121235170819093718215906162109375 : Int) = (21586762059916454190696520914643036504966766559757691446464741924831246545198366267083272498506111516919911633489120756 : Int) * 1 * 21488627697494416842580146186320228741464137903054896428656765708206869972972354091473121235170819093718215906162109375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G021082P03LogY ^ 2) * q11EdgeS001G021082P03LogH1)) = N3.frac (21586762059916454190696520914643036504966766559757691446464741924831246545198366267083272498506111516919911633489120756) (21488627697494416842580146186320228741464137903054896428656765708206869972972354091473121235170819093718215906162109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21488627697494416842580146186320228741464137903054896428656765708206869972972354091473121235170819093718215906162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21488627697494416842580146186320228741464137903054896428656765708206869972972354091473121235170819093718215906162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21586762059916454190696520914643036504966766559757691446464741924831246545198366267083272498506111516919911633489120756 : Int) * 21488627697494416842580146186320228741464137903054896428656765708206869972972354091473121235170819093718215906162109375 = (21586762059916454190696520914643036504966766559757691446464741924831246545198366267083272498506111516919911633489120756 : Int) * 21488627697494416842580146186320228741464137903054896428656765708206869972972354091473121235170819093718215906162109375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G021082P03LogY ^ 2) * q11EdgeS001G021082P03LogH1)) = q11EdgeS001G021082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P03LogY ^ 2) 0 5 q11EdgeS001G021082P03LogH1 q11EdgeS001G021082P03LogH0 q11EdgeS001G021082P03LogH1_exact hBridge32
theorem q11EdgeS001G021082P03LogP0_exact : (q11EdgeS001G021082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G021082P03LogP0 := by
  have hBridge1 : q11EdgeS001G021082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G021082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G021082P03LogP1_exact : (q11EdgeS001G021082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G021082P03LogP1 := by
  have hBridge1 : q11EdgeS001G021082P03LogP1 = N3.frac (3294128739643917908209) (242419662475076998314225) := rfl
  have hBridge2 : q11EdgeS001G021082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G021082P03LogY = N3.frac (-57394500953) (492361312935) := rfl
  have hInt4 : (492361312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492361312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242419662475076998314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57394500953 : Int) * (-57394500953 : Int) * (242419662475076998314225 : Int) = (3294128739643917908209 : Int) * 492361312935 * 492361312935 := rfl
  have hBridge8 : (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogY) = N3.frac (3294128739643917908209) (242419662475076998314225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P03LogY ^ 2) = (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogY) := pow_two q11EdgeS001G021082P03LogY
  have hBridge10 : (q11EdgeS001G021082P03LogY ^ 2) = N3.frac (3294128739643917908209) (242419662475076998314225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242419662475076998314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (242419662475076998314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3294128739643917908209 : Int) * (242419662475076998314225 : Int) = (3294128739643917908209 : Int) * 1 * 242419662475076998314225 := rfl
  have hBridge15 : (q11EdgeS001G021082P03LogP0 * (q11EdgeS001G021082P03LogY ^ 2)) = N3.frac (3294128739643917908209) (242419662475076998314225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (242419662475076998314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (242419662475076998314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3294128739643917908209 : Int) * 242419662475076998314225 = (3294128739643917908209 : Int) * 242419662475076998314225 := rfl
  have hBridge19 : (q11EdgeS001G021082P03LogP0 * (q11EdgeS001G021082P03LogY ^ 2)) = q11EdgeS001G021082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P03LogY ^ 2) 0 q11EdgeS001G021082P03LogP0 q11EdgeS001G021082P03LogP1 q11EdgeS001G021082P03LogP0_exact hBridge19
theorem q11EdgeS001G021082P03LogP2_exact : (q11EdgeS001G021082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G021082P03LogP2 := by
  have hBridge1 : q11EdgeS001G021082P03LogP2 = N3.frac (10851284153348027095390692109414254149587681) (58767292754530254936316142911154143491837350625) := rfl
  have hBridge2 : q11EdgeS001G021082P03LogP1 = N3.frac (3294128739643917908209) (242419662475076998314225) := rfl
  have hBridge3 : q11EdgeS001G021082P03LogY = N3.frac (-57394500953) (492361312935) := rfl
  have hInt4 : (492361312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492361312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242419662475076998314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57394500953 : Int) * (-57394500953 : Int) * (242419662475076998314225 : Int) = (3294128739643917908209 : Int) * 492361312935 * 492361312935 := rfl
  have hBridge8 : (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogY) = N3.frac (3294128739643917908209) (242419662475076998314225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P03LogY ^ 2) = (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogY) := pow_two q11EdgeS001G021082P03LogY
  have hBridge10 : (q11EdgeS001G021082P03LogY ^ 2) = N3.frac (3294128739643917908209) (242419662475076998314225) := hBridge9.trans hBridge8
  have hInt11 : (242419662475076998314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242419662475076998314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58767292754530254936316142911154143491837350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3294128739643917908209 : Int) * (3294128739643917908209 : Int) * (58767292754530254936316142911154143491837350625 : Int) = (10851284153348027095390692109414254149587681 : Int) * 242419662475076998314225 * 242419662475076998314225 := rfl
  have hBridge15 : (q11EdgeS001G021082P03LogP1 * (q11EdgeS001G021082P03LogY ^ 2)) = N3.frac (10851284153348027095390692109414254149587681) (58767292754530254936316142911154143491837350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58767292754530254936316142911154143491837350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58767292754530254936316142911154143491837350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10851284153348027095390692109414254149587681 : Int) * 58767292754530254936316142911154143491837350625 = (10851284153348027095390692109414254149587681 : Int) * 58767292754530254936316142911154143491837350625 := rfl
  have hBridge19 : (q11EdgeS001G021082P03LogP1 * (q11EdgeS001G021082P03LogY ^ 2)) = q11EdgeS001G021082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P03LogY ^ 2) 1 q11EdgeS001G021082P03LogP1 q11EdgeS001G021082P03LogP2 q11EdgeS001G021082P03LogP1_exact hBridge19
theorem q11EdgeS001G021082P03LogP3_exact : (q11EdgeS001G021082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G021082P03LogP3 := by
  have hBridge1 : q11EdgeS001G021082P03LogP3 = N3.frac (35745526991586355317282504501963055619109573270714656729355173329) (14246347274127262411311127870777707205724741509108725527921015250140625) := rfl
  have hBridge2 : q11EdgeS001G021082P03LogP2 = N3.frac (10851284153348027095390692109414254149587681) (58767292754530254936316142911154143491837350625) := rfl
  have hBridge3 : q11EdgeS001G021082P03LogY = N3.frac (-57394500953) (492361312935) := rfl
  have hInt4 : (492361312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492361312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242419662475076998314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57394500953 : Int) * (-57394500953 : Int) * (242419662475076998314225 : Int) = (3294128739643917908209 : Int) * 492361312935 * 492361312935 := rfl
  have hBridge8 : (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogY) = N3.frac (3294128739643917908209) (242419662475076998314225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P03LogY ^ 2) = (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogY) := pow_two q11EdgeS001G021082P03LogY
  have hBridge10 : (q11EdgeS001G021082P03LogY ^ 2) = N3.frac (3294128739643917908209) (242419662475076998314225) := hBridge9.trans hBridge8
  have hInt11 : (58767292754530254936316142911154143491837350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242419662475076998314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14246347274127262411311127870777707205724741509108725527921015250140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10851284153348027095390692109414254149587681 : Int) * (3294128739643917908209 : Int) * (14246347274127262411311127870777707205724741509108725527921015250140625 : Int) = (35745526991586355317282504501963055619109573270714656729355173329 : Int) * 58767292754530254936316142911154143491837350625 * 242419662475076998314225 := rfl
  have hBridge15 : (q11EdgeS001G021082P03LogP2 * (q11EdgeS001G021082P03LogY ^ 2)) = N3.frac (35745526991586355317282504501963055619109573270714656729355173329) (14246347274127262411311127870777707205724741509108725527921015250140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14246347274127262411311127870777707205724741509108725527921015250140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14246347274127262411311127870777707205724741509108725527921015250140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35745526991586355317282504501963055619109573270714656729355173329 : Int) * 14246347274127262411311127870777707205724741509108725527921015250140625 = (35745526991586355317282504501963055619109573270714656729355173329 : Int) * 14246347274127262411311127870777707205724741509108725527921015250140625 := rfl
  have hBridge19 : (q11EdgeS001G021082P03LogP2 * (q11EdgeS001G021082P03LogY ^ 2)) = q11EdgeS001G021082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P03LogY ^ 2) 2 q11EdgeS001G021082P03LogP2 q11EdgeS001G021082P03LogP3 q11EdgeS001G021082P03LogP2_exact hBridge19
theorem q11EdgeS001G021082P03LogP4_exact : (q11EdgeS001G021082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G021082P03LogP4 := by
  have hBridge1 : q11EdgeS001G021082P03LogP4 = N3.frac (117750367776702009219176396120304158236380959009542337668333821641069070786422306957761) (3453594697696664198669769963809282361984200521489310820921603959746306150128758219819187890625) := rfl
  have hBridge2 : q11EdgeS001G021082P03LogP3 = N3.frac (35745526991586355317282504501963055619109573270714656729355173329) (14246347274127262411311127870777707205724741509108725527921015250140625) := rfl
  have hBridge3 : q11EdgeS001G021082P03LogY = N3.frac (-57394500953) (492361312935) := rfl
  have hInt4 : (492361312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492361312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242419662475076998314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57394500953 : Int) * (-57394500953 : Int) * (242419662475076998314225 : Int) = (3294128739643917908209 : Int) * 492361312935 * 492361312935 := rfl
  have hBridge8 : (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogY) = N3.frac (3294128739643917908209) (242419662475076998314225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P03LogY ^ 2) = (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogY) := pow_two q11EdgeS001G021082P03LogY
  have hBridge10 : (q11EdgeS001G021082P03LogY ^ 2) = N3.frac (3294128739643917908209) (242419662475076998314225) := hBridge9.trans hBridge8
  have hInt11 : (14246347274127262411311127870777707205724741509108725527921015250140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242419662475076998314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3453594697696664198669769963809282361984200521489310820921603959746306150128758219819187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35745526991586355317282504501963055619109573270714656729355173329 : Int) * (3294128739643917908209 : Int) * (3453594697696664198669769963809282361984200521489310820921603959746306150128758219819187890625 : Int) = (117750367776702009219176396120304158236380959009542337668333821641069070786422306957761 : Int) * 14246347274127262411311127870777707205724741509108725527921015250140625 * 242419662475076998314225 := rfl
  have hBridge15 : (q11EdgeS001G021082P03LogP3 * (q11EdgeS001G021082P03LogY ^ 2)) = N3.frac (117750367776702009219176396120304158236380959009542337668333821641069070786422306957761) (3453594697696664198669769963809282361984200521489310820921603959746306150128758219819187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3453594697696664198669769963809282361984200521489310820921603959746306150128758219819187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3453594697696664198669769963809282361984200521489310820921603959746306150128758219819187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (117750367776702009219176396120304158236380959009542337668333821641069070786422306957761 : Int) * 3453594697696664198669769963809282361984200521489310820921603959746306150128758219819187890625 = (117750367776702009219176396120304158236380959009542337668333821641069070786422306957761 : Int) * 3453594697696664198669769963809282361984200521489310820921603959746306150128758219819187890625 := rfl
  have hBridge19 : (q11EdgeS001G021082P03LogP3 * (q11EdgeS001G021082P03LogY ^ 2)) = q11EdgeS001G021082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P03LogY ^ 2) 3 q11EdgeS001G021082P03LogP3 q11EdgeS001G021082P03LogP4 q11EdgeS001G021082P03LogP3_exact hBridge19
theorem q11EdgeS001G021082P03LogP5_exact : (q11EdgeS001G021082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G021082P03LogP5 := by
  have hBridge1 : q11EdgeS001G021082P03LogP5 = N3.frac (387884870596875193717546312151481527467239509110129355438362566655363229611023144007520571688516569638160049) (837219260941340915944681020246242678238862515703437523194419443176891037908013795771680048123538406248761658681640625) := rfl
  have hBridge2 : q11EdgeS001G021082P03LogP4 = N3.frac (117750367776702009219176396120304158236380959009542337668333821641069070786422306957761) (3453594697696664198669769963809282361984200521489310820921603959746306150128758219819187890625) := rfl
  have hBridge3 : q11EdgeS001G021082P03LogY = N3.frac (-57394500953) (492361312935) := rfl
  have hInt4 : (492361312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492361312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242419662475076998314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57394500953 : Int) * (-57394500953 : Int) * (242419662475076998314225 : Int) = (3294128739643917908209 : Int) * 492361312935 * 492361312935 := rfl
  have hBridge8 : (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogY) = N3.frac (3294128739643917908209) (242419662475076998314225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P03LogY ^ 2) = (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogY) := pow_two q11EdgeS001G021082P03LogY
  have hBridge10 : (q11EdgeS001G021082P03LogY ^ 2) = N3.frac (3294128739643917908209) (242419662475076998314225) := hBridge9.trans hBridge8
  have hInt11 : (3453594697696664198669769963809282361984200521489310820921603959746306150128758219819187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242419662475076998314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (837219260941340915944681020246242678238862515703437523194419443176891037908013795771680048123538406248761658681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117750367776702009219176396120304158236380959009542337668333821641069070786422306957761 : Int) * (3294128739643917908209 : Int) * (837219260941340915944681020246242678238862515703437523194419443176891037908013795771680048123538406248761658681640625 : Int) = (387884870596875193717546312151481527467239509110129355438362566655363229611023144007520571688516569638160049 : Int) * 3453594697696664198669769963809282361984200521489310820921603959746306150128758219819187890625 * 242419662475076998314225 := rfl
  have hBridge15 : (q11EdgeS001G021082P03LogP4 * (q11EdgeS001G021082P03LogY ^ 2)) = N3.frac (387884870596875193717546312151481527467239509110129355438362566655363229611023144007520571688516569638160049) (837219260941340915944681020246242678238862515703437523194419443176891037908013795771680048123538406248761658681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (837219260941340915944681020246242678238862515703437523194419443176891037908013795771680048123538406248761658681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (837219260941340915944681020246242678238862515703437523194419443176891037908013795771680048123538406248761658681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (387884870596875193717546312151481527467239509110129355438362566655363229611023144007520571688516569638160049 : Int) * 837219260941340915944681020246242678238862515703437523194419443176891037908013795771680048123538406248761658681640625 = (387884870596875193717546312151481527467239509110129355438362566655363229611023144007520571688516569638160049 : Int) * 837219260941340915944681020246242678238862515703437523194419443176891037908013795771680048123538406248761658681640625 := rfl
  have hBridge19 : (q11EdgeS001G021082P03LogP4 * (q11EdgeS001G021082P03LogY ^ 2)) = q11EdgeS001G021082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P03LogY ^ 2) 4 q11EdgeS001G021082P03LogP4 q11EdgeS001G021082P03LogP5 q11EdgeS001G021082P03LogP4_exact hBridge19
theorem q11EdgeS001G021082P03LogP6_exact : (q11EdgeS001G021082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G021082P03LogP6 := by
  have hBridge1 : q11EdgeS001G021082P03LogP6 = N3.frac (1277742699906228673721820079452104300758115691462938468238850567488511005298376954091533738950461408208963265120188509775632942241) (202958410655033280088946102336771549307519392265371353075631852497842946763565318257009687062692400342225811516147671645460348039082275390625) := rfl
  have hBridge2 : q11EdgeS001G021082P03LogP5 = N3.frac (387884870596875193717546312151481527467239509110129355438362566655363229611023144007520571688516569638160049) (837219260941340915944681020246242678238862515703437523194419443176891037908013795771680048123538406248761658681640625) := rfl
  have hBridge3 : q11EdgeS001G021082P03LogY = N3.frac (-57394500953) (492361312935) := rfl
  have hInt4 : (492361312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492361312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242419662475076998314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57394500953 : Int) * (-57394500953 : Int) * (242419662475076998314225 : Int) = (3294128739643917908209 : Int) * 492361312935 * 492361312935 := rfl
  have hBridge8 : (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogY) = N3.frac (3294128739643917908209) (242419662475076998314225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P03LogY ^ 2) = (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogY) := pow_two q11EdgeS001G021082P03LogY
  have hBridge10 : (q11EdgeS001G021082P03LogY ^ 2) = N3.frac (3294128739643917908209) (242419662475076998314225) := hBridge9.trans hBridge8
  have hInt11 : (837219260941340915944681020246242678238862515703437523194419443176891037908013795771680048123538406248761658681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242419662475076998314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (202958410655033280088946102336771549307519392265371353075631852497842946763565318257009687062692400342225811516147671645460348039082275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (387884870596875193717546312151481527467239509110129355438362566655363229611023144007520571688516569638160049 : Int) * (3294128739643917908209 : Int) * (202958410655033280088946102336771549307519392265371353075631852497842946763565318257009687062692400342225811516147671645460348039082275390625 : Int) = (1277742699906228673721820079452104300758115691462938468238850567488511005298376954091533738950461408208963265120188509775632942241 : Int) * 837219260941340915944681020246242678238862515703437523194419443176891037908013795771680048123538406248761658681640625 * 242419662475076998314225 := rfl
  have hBridge15 : (q11EdgeS001G021082P03LogP5 * (q11EdgeS001G021082P03LogY ^ 2)) = N3.frac (1277742699906228673721820079452104300758115691462938468238850567488511005298376954091533738950461408208963265120188509775632942241) (202958410655033280088946102336771549307519392265371353075631852497842946763565318257009687062692400342225811516147671645460348039082275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (202958410655033280088946102336771549307519392265371353075631852497842946763565318257009687062692400342225811516147671645460348039082275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (202958410655033280088946102336771549307519392265371353075631852497842946763565318257009687062692400342225811516147671645460348039082275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1277742699906228673721820079452104300758115691462938468238850567488511005298376954091533738950461408208963265120188509775632942241 : Int) * 202958410655033280088946102336771549307519392265371353075631852497842946763565318257009687062692400342225811516147671645460348039082275390625 = (1277742699906228673721820079452104300758115691462938468238850567488511005298376954091533738950461408208963265120188509775632942241 : Int) * 202958410655033280088946102336771549307519392265371353075631852497842946763565318257009687062692400342225811516147671645460348039082275390625 := rfl
  have hBridge19 : (q11EdgeS001G021082P03LogP5 * (q11EdgeS001G021082P03LogY ^ 2)) = q11EdgeS001G021082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P03LogY ^ 2) 5 q11EdgeS001G021082P03LogP5 q11EdgeS001G021082P03LogP6 q11EdgeS001G021082P03LogP5_exact hBridge19
def q11EdgeS001G021082P03LogPositive : QI := ⟨((316684057605 : Rat) / 274877906944), ((1266736230425 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G021082P03LogPositive_exact : logPos q11EdgeS001G021082P03LogArgument q11EdgeS001G021082P03LogK = q11EdgeS001G021082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G021082P03LogArgument q11EdgeS001G021082P03LogK q11EdgeS001G021082P03LogDown q11EdgeS001G021082P03LogUp q11EdgeS001G021082P03LogY q11EdgeS001G021082P03LogH0 q11EdgeS001G021082P03LogP6 q11EdgeS001G021082P03LogPositive
    q11EdgeS001G021082P03LogDown_exact q11EdgeS001G021082P03LogUp_exact q11EdgeS001G021082P03LogY_exact q11EdgeS001G021082P03LogH0_exact q11EdgeS001G021082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P03LogDown = N3.frac (217483405991) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G021082P03LogUp = N3.frac (869933623965) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G021082P03LogY = N3.frac (-57394500953) (492361312935) := rfl
  have hBridge7 : q11EdgeS001G021082P03LogH0 = N3.frac (21586762059916454190696520914643036504966766559757691446464741924831246545198366267083272498506111516919911633489120756) (21488627697494416842580146186320228741464137903054896428656765708206869972972354091473121235170819093718215906162109375) := rfl
  have hBridge8 : q11EdgeS001G021082P03LogP6 = N3.frac (1277742699906228673721820079452104300758115691462938468238850567488511005298376954091533738950461408208963265120188509775632942241) (202958410655033280088946102336771549307519392265371353075631852497842946763565318257009687062692400342225811516147671645460348039082275390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (217483405991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217483405990 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G021082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (492361312935 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 492361312934 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-57394500953 : Int) * 1 < (0 : Int) * 492361312935 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57394500952 rfl
  have hBridge16 : q11EdgeS001G021082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G021082P03LogY) = N3.frac (57394500953) (492361312935) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-57394500953) (492361312935))
  have hInt18 : (492361312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (21488627697494416842580146186320228741464137903054896428656765708206869972972354091473121235170819093718215906162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10580168946309757086444937989260860959496805612166006552993887722563419604479496224935425059611133387982467594483776928824072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-57394500953 : Int) * (21586762059916454190696520914643036504966766559757691446464741924831246545198366267083272498506111516919911633489120756 : Int) * (10580168946309757086444937989260860959496805612166006552993887722563419604479496224935425059611133387982467594483776928824072265625 : Int) = (-1238961435620059173148312313369264190339128872547341353173200578885626034202565590290153935945867708534184143872967127945374080468 : Int) * 492361312935 * 21488627697494416842580146186320228741464137903054896428656765708206869972972354091473121235170819093718215906162109375 := rfl
  have hBridge22 : (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogH0) = N3.frac (-1238961435620059173148312313369264190339128872547341353173200578885626034202565590290153935945867708534184143872967127945374080468) (10580168946309757086444937989260860959496805612166006552993887722563419604479496224935425059611133387982467594483776928824072265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10580168946309757086444937989260860959496805612166006552993887722563419604479496224935425059611133387982467594483776928824072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10580168946309757086444937989260860959496805612166006552993887722563419604479496224935425059611133387982467594483776928824072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1238961435620059173148312313369264190339128872547341353173200578885626034202565590290153935945867708534184143872967127945374080468 : Int) * (10580168946309757086444937989260860959496805612166006552993887722563419604479496224935425059611133387982467594483776928824072265625 : Int) = (-2477922871240118346296624626738528380678257745094682706346401157771252068405131180580307871891735417068368287745934255890748160936 : Int) * 1 * 10580168946309757086444937989260860959496805612166006552993887722563419604479496224935425059611133387982467594483776928824072265625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogH0)) = N3.frac (-2477922871240118346296624626738528380678257745094682706346401157771252068405131180580307871891735417068368287745934255890748160936) (10580168946309757086444937989260860959496805612166006552993887722563419604479496224935425059611133387982467594483776928824072265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (492361312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (202958410655033280088946102336771549307519392265371353075631852497842946763565318257009687062692400342225811516147671645460348039082275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99928869541313079150713096526983711546204338043751523335655549250544212523938329118652415289200713888544943878336310564702128793004601803815364990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57394500953 : Int) * (1277742699906228673721820079452104300758115691462938468238850567488511005298376954091533738950461408208963265120188509775632942241 : Int) * (99928869541313079150713096526983711546204338043751523335655549250544212523938329118652415289200713888544943878336310564702128793004601803815364990234375 : Int) = (73335404607456834624562928607008336007717069676153875879515069127343935710148684140959770429423910513239064143082651083857214719629268455673 : Int) * 492361312935 * 202958410655033280088946102336771549307519392265371353075631852497842946763565318257009687062692400342225811516147671645460348039082275390625 := rfl
  have hBridge32 : ((-q11EdgeS001G021082P03LogY) * q11EdgeS001G021082P03LogP6) = N3.frac (73335404607456834624562928607008336007717069676153875879515069127343935710148684140959770429423910513239064143082651083857214719629268455673) (99928869541313079150713096526983711546204338043751523335655549250544212523938329118652415289200713888544943878336310564702128793004601803815364990234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (492361312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (492361312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (242419662475076998314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-57394500953 : Int) * (-57394500953 : Int) * (242419662475076998314225 : Int) = (3294128739643917908209 : Int) * 492361312935 * 492361312935 := rfl
  have hBridge37 : (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogY) = N3.frac (3294128739643917908209) (242419662475076998314225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G021082P03LogY ^ 2) = (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogY) := pow_two q11EdgeS001G021082P03LogY
  have hBridge39 : (q11EdgeS001G021082P03LogY ^ 2) = N3.frac (3294128739643917908209) (242419662475076998314225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (242419662475076998314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (242419662475076998314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 242419662475076998314225 - (3294128739643917908209 : Int) * 1) * (242419662475076998314225 : Int) = (239125533735433080406016 : Int) * 1 * 242419662475076998314225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G021082P03LogY ^ 2)) = N3.frac (239125533735433080406016) (242419662475076998314225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (99928869541313079150713096526983711546204338043751523335655549250544212523938329118652415289200713888544943878336310564702128793004601803815364990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (242419662475076998314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (98570982323274361784311559800320038261287593325278558168067903067446956811292579804346174843352544263550038792364262881479635716417498225049600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (239125533735433080406016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (73335404607456834624562928607008336007717069676153875879515069127343935710148684140959770429423910513239064143082651083857214719629268455673 : Int) * 242419662475076998314225 * (98570982323274361784311559800320038261287593325278558168067903067446956811292579804346174843352544263550038792364262881479635716417498225049600000000000 : Int) = (73335404607456834624562928607008336007717069676153875879515069127343935710148684140959770429423910513239064143082651083857214719629268455673 : Int) * 99928869541313079150713096526983711546204338043751523335655549250544212523938329118652415289200713888544943878336310564702128793004601803815364990234375 * (239125533735433080406016 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G021082P03LogY) * q11EdgeS001G021082P03LogP6) / ((1 : Rat) - (q11EdgeS001G021082P03LogY ^ 2))) = N3.frac (73335404607456834624562928607008336007717069676153875879515069127343935710148684140959770429423910513239064143082651083857214719629268455673) (98570982323274361784311559800320038261287593325278558168067903067446956811292579804346174843352544263550038792364262881479635716417498225049600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (98570982323274361784311559800320038261287593325278558168067903067446956811292579804346174843352544263550038792364262881479635716417498225049600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (49285491161637180892155779900160019130643796662639279084033951533723478405646289902173087421676272131775019396182131440739817858208749112524800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (73335404607456834624562928607008336007717069676153875879515069127343935710148684140959770429423910513239064143082651083857214719629268455673 : Int) * (49285491161637180892155779900160019130643796662639279084033951533723478405646289902173087421676272131775019396182131440739817858208749112524800000000000 : Int) = (73335404607456834624562928607008336007717069676153875879515069127343935710148684140959770429423910513239064143082651083857214719629268455673 : Int) * 1 * 98570982323274361784311559800320038261287593325278558168067903067446956811292579804346174843352544263550038792364262881479635716417498225049600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G021082P03LogY) * q11EdgeS001G021082P03LogP6) / ((1 : Rat) - (q11EdgeS001G021082P03LogY ^ 2)))) = N3.frac (73335404607456834624562928607008336007717069676153875879515069127343935710148684140959770429423910513239064143082651083857214719629268455673) (49285491161637180892155779900160019130643796662639279084033951533723478405646289902173087421676272131775019396182131440739817858208749112524800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G021082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G021082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G021082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G021082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((869933623965 : Int) * 274877906944 - (217483405991 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G021082P03LogUp - q11EdgeS001G021082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (869933623964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (217483405991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (869933623964 : Int) = (1 : Int) * 1099511627776 * (217483405991 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G021082P03LogUp - q11EdgeS001G021082P03LogDown) / q11EdgeS001G021082P03LogDown) = N3.frac (1) (869933623964) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (10580168946309757086444937989260860959496805612166006552993887722563419604479496224935425059611133387982467594483776928824072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (49285491161637180892155779900160019130643796662639279084033951533723478405646289902173087421676272131775019396182131440739817858208749112524800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (758996563889212585739199010462464294611914468604644897894122853619341567446952864493465546293814590829335298701204824187393195016414736332881920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2477922871240118346296624626738528380678257745094682706346401157771252068405131180580307871891735417068368287745934255890748160936 : Int) * 49285491161637180892155779900160019130643796662639279084033951533723478405646289902173087421676272131775019396182131440739817858208749112524800000000000 - (73335404607456834624562928607008336007717069676153875879515069127343935710148684140959770429423910513239064143082651083857214719629268455673 : Int) * 10580168946309757086444937989260860959496805612166006552993887722563419604479496224935425059611133387982467594483776928824072265625) * (758996563889212585739199010462464294611914468604644897894122853619341567446952864493465546293814590829335298701204824187393195016414736332881920000000000 : Int) = (-177760388743288401454724513485409604300983501652510260614792734828734468167545409636454598009969789531471993066267903102978327753876926675453141191394657 : Int) * 10580168946309757086444937989260860959496805612166006552993887722563419604479496224935425059611133387982467594483776928824072265625 * 49285491161637180892155779900160019130643796662639279084033951533723478405646289902173087421676272131775019396182131440739817858208749112524800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082P03LogY) * q11EdgeS001G021082P03LogP6) / ((1 : Rat) - (q11EdgeS001G021082P03LogY ^ 2))))) = N3.frac (-177760388743288401454724513485409604300983501652510260614792734828734468167545409636454598009969789531471993066267903102978327753876926675453141191394657) (758996563889212585739199010462464294611914468604644897894122853619341567446952864493465546293814590829335298701204824187393195016414736332881920000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G021082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (758996563889212585739199010462464294611914468604644897894122853619341567446952864493465546293814590829335298701204824187393195016414736332881920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (37060379096152958288046826682737514385347386162336176654986467461881912472995745336594997377627665567838637631894766806025058350410875797504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-177760388743288401454724513485409604300983501652510260614792734828734468167545409636454598009969789531471993066267903102978327753876926675453141191394657 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 758996563889212585739199010462464294611914468604644897894122853619341567446952864493465546293814590829335298701204824187393195016414736332881920000000000) * (37060379096152958288046826682737514385347386162336176654986467461881912472995745336594997377627665567838637631894766806025058350410875797504000000000000000000000 : Int) = (42696888080356435674966474907067309676717846406155869983092758470719449201616766124827565359212908066854548407346214785945749444353753226168031782734600596262211 : Int) * 758996563889212585739199010462464294611914468604644897894122853619341567446952864493465546293814590829335298701204824187393195016414736332881920000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082P03LogY) * q11EdgeS001G021082P03LogP6) / ((1 : Rat) - (q11EdgeS001G021082P03LogY ^ 2))))) + ((q11EdgeS001G021082P03LogK : Rat) * L2.lo)) = N3.frac (42696888080356435674966474907067309676717846406155869983092758470719449201616766124827565359212908066854548407346214785945749444353753226168031782734600596262211) (37060379096152958288046826682737514385347386162336176654986467461881912472995745336594997377627665567838637631894766806025058350410875797504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (10580168946309757086444937989260860959496805612166006552993887722563419604479496224935425059611133387982467594483776928824072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (49285491161637180892155779900160019130643796662639279084033951533723478405646289902173087421676272131775019396182131440739817858208749112524800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3794982819446062928695995052312321473059572343023224489470614268096707837234764322467327731469072954146676493506024120936965975082073681664409600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2477922871240118346296624626738528380678257745094682706346401157771252068405131180580307871891735417068368287745934255890748160936 : Int) * 49285491161637180892155779900160019130643796662639279084033951533723478405646289902173087421676272131775019396182131440739817858208749112524800000000000 + (73335404607456834624562928607008336007717069676153875879515069127343935710148684140959770429423910513239064143082651083857214719629268455673 : Int) * 10580168946309757086444937989260860959496805612166006552993887722563419604479496224935425059611133387982467594483776928824072265625) * (3794982819446062928695995052312321473059572343023224489470614268096707837234764322467327731469072954146676493506024120936965975082073681664409600000000000 : Int) = (-888801943705148354964074214894865330499438224517362874343835977258227020192116082082910092692141143011228683112300699636856910502470622310442798614799643 : Int) * 10580168946309757086444937989260860959496805612166006552993887722563419604479496224935425059611133387982467594483776928824072265625 * 49285491161637180892155779900160019130643796662639279084033951533723478405646289902173087421676272131775019396182131440739817858208749112524800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082P03LogY) * q11EdgeS001G021082P03LogP6) / ((1 : Rat) - (q11EdgeS001G021082P03LogY ^ 2))))) = N3.frac (-888801943705148354964074214894865330499438224517362874343835977258227020192116082082910092692141143011228683112300699636856910502470622310442798614799643) (3794982819446062928695995052312321473059572343023224489470614268096707837234764322467327731469072954146676493506024120936965975082073681664409600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3794982819446062928695995052312321473059572343023224489470614268096707837234764322467327731469072954146676493506024120936965975082073681664409600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (869933623964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3794982819446062928695995052312321473059572343023224489470614268096707837234764322467327731469072954146676493506024120936965975082073681664409600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-888801943705148354964074214894865330499438224517362874343835977258227020192116082082910092692141143011228683112300699636856910502470622310442798614799643 : Int) * 869933623964 + (1 : Int) * 3794982819446062928695995052312321473059572343023224489470614268096707837234764322467327731469072954146676493506024120936965975082073681664409600000000000) * (3794982819446062928695995052312321473059572343023224489470614268096707837234764322467327731469072954146676493506024120936965975082073681664409600000000000 : Int) = (-888801943700785972921460916983954746156850378402114046114646640502896098081110724468142282318830444418311370947928375373846899758932186139076398614799643 : Int) * 3794982819446062928695995052312321473059572343023224489470614268096707837234764322467327731469072954146676493506024120936965975082073681664409600000000000 * 869933623964 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082P03LogY) * q11EdgeS001G021082P03LogP6) / ((1 : Rat) - (q11EdgeS001G021082P03LogY ^ 2))))) + ((q11EdgeS001G021082P03LogUp - q11EdgeS001G021082P03LogDown) / q11EdgeS001G021082P03LogDown)) = N3.frac (-888801943700785972921460916983954746156850378402114046114646640502896098081110724468142282318830444418311370947928375373846899758932186139076398614799643) (3794982819446062928695995052312321473059572343023224489470614268096707837234764322467327731469072954146676493506024120936965975082073681664409600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G021082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3794982819446062928695995052312321473059572343023224489470614268096707837234764322467327731469072954146676493506024120936965975082073681664409600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (37060379096152958288046826682737514385347386162336176654986467461881912472995745336594997377627665567838637631894766806025058350410875797504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-888801943700785972921460916983954746156850378402114046114646640502896098081110724468142282318830444418311370947928375373846899758932186139076398614799643 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3794982819446062928695995052312321473059572343023224489470614268096707837234764322467327731469072954146676493506024120936965975082073681664409600000000000) * (37060379096152958288046826682737514385347386162336176654986467461881912472995745336594997377627665567838637631894766806025058350410875797504000000000000000000000 : Int) = (42696888080509326635510924282867948360364908124564677599356783649692327050596820346022136876844627128221572331626969532521316749016492439840524353948836820513469 : Int) * 3794982819446062928695995052312321473059572343023224489470614268096707837234764322467327731469072954146676493506024120936965975082073681664409600000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082P03LogY) * q11EdgeS001G021082P03LogP6) / ((1 : Rat) - (q11EdgeS001G021082P03LogY ^ 2))))) + ((q11EdgeS001G021082P03LogUp - q11EdgeS001G021082P03LogDown) / q11EdgeS001G021082P03LogDown)) + ((q11EdgeS001G021082P03LogK : Rat) * L2.hi)) = N3.frac (42696888080509326635510924282867948360364908124564677599356783649692327050596820346022136876844627128221572331626969532521316749016492439840524353948836820513469) (37060379096152958288046826682737514385347386162336176654986467461881912472995745336594997377627665567838637631894766806025058350410875797504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (37060379096152958288046826682737514385347386162336176654986467461881912472995745336594997377627665567838637631894766806025058350410875797504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1266736230420 : Int) * 37060379096152958288046826682737514385347386162336176654986467461881912472995745336594997377627665567838637631894766806025058350410875797504000000000000000000000 ≤ (42696888080356435674966474907067309676717846406155869983092758470719449201616766124827565359212908066854548407346214785945749444353753226168031782734600596262211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5431373727892302764243730229644401623793635154973776162475180268783640465610939057360383029541330935892469698204620329626476177995899456943874193483797926772736 rfl
  have hInt115 : (42696888080356435674966474907067309676717846406155869983092758470719449201616766124827565359212908066854548407346214785945749444353753226168031782734600596262211 : Int) * 1099511627776 < ((1266736230420 : Int)+1) * 37060379096152958288046826682737514385347386162336176654986467461881912472995745336594997377627665567838637631894766806025058350410875797504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31629005368260655523803096453093112761553751007362400492511287193098272007384806279234614348086334631946167933690146476398582172414976340560125806516202073227263 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082P03LogY) * q11EdgeS001G021082P03LogP6) / ((1 : Rat) - (q11EdgeS001G021082P03LogY ^ 2))))) + ((q11EdgeS001G021082P03LogK : Rat) * L2.lo))) = N3.frac (1266736230420) 1099511627776 := root129_rdn_cert (1266736230420 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (37060379096152958288046826682737514385347386162336176654986467461881912472995745336594997377627665567838637631894766806025058350410875797504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1266736230425 : Int)-1) * 37060379096152958288046826682737514385347386162336176654986467461881912472995745336594997377627665567838637631894766806025058350410875797504000000000000000000000 < (42696888080509326635510924282867948360364908124564677599356783649692327050596820346022136876844627128221572331626969532521316749016492439840524353948836820513469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25295246243744194000243805815909086369607897279313765864847961908528908676011246277078503171813979419205940607765922045899550296380978197960345944568648322514943 rfl
  have hInt119 : (42696888080509326635510924282867948360364908124564677599356783649692327050596820346022136876844627128221572331626969532521316749016492439840524353948836820513469 : Int) * 1099511627776 ≤ (1266736230425 : Int) * 37060379096152958288046826682737514385347386162336176654986467461881912472995745336594997377627665567838637631894766806025058350410875797504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11765132852408764287803020866828428015739488883022410790138505553353003796984499059516494205813686148632697024128844760125508054029897599543654055431351677485056 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082P03LogY) * q11EdgeS001G021082P03LogP6) / ((1 : Rat) - (q11EdgeS001G021082P03LogY ^ 2))))) + ((q11EdgeS001G021082P03LogUp - q11EdgeS001G021082P03LogDown) / q11EdgeS001G021082P03LogDown)) + ((q11EdgeS001G021082P03LogK : Rat) * L2.hi))) = N3.frac (1266736230425) 1099511627776 := root129_rup_cert (1266736230425 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G021082P03LogPositive.lo = N3.frac (316684057605) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G021082P03LogPositive.hi = N3.frac (1266736230425) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1266736230420 : Int) * 274877906944 = (316684057605 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082P03LogY) * q11EdgeS001G021082P03LogP6) / ((1 : Rat) - (q11EdgeS001G021082P03LogY ^ 2))))) + ((q11EdgeS001G021082P03LogK : Rat) * L2.lo))) = q11EdgeS001G021082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1266736230425 : Int) * 1099511627776 = (1266736230425 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G021082P03LogY * q11EdgeS001G021082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082P03LogY) * q11EdgeS001G021082P03LogP6) / ((1 : Rat) - (q11EdgeS001G021082P03LogY ^ 2))))) + ((q11EdgeS001G021082P03LogUp - q11EdgeS001G021082P03LogDown) / q11EdgeS001G021082P03LogDown)) + ((q11EdgeS001G021082P03LogK : Rat) * L2.hi))) = q11EdgeS001G021082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G021082P03LogValue : QI := ⟨((316684057605 : Rat) / 274877906944), ((1266736230425 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G021082P03LogValue_exact : logI q11EdgeS001G021082P03LogArgument = q11EdgeS001G021082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G021082P03LogArgument q11EdgeS001G021082P03LogK q11EdgeS001G021082P03LogPositive q11EdgeS001G021082P03LogValue q11EdgeS001G021082P03LogK_exact q11EdgeS001G021082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P03LogArgument = N3.frac (12715680324971274179375827399755314241) (4017846300925743376256154741376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4017846300925743376256154741376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4017846300925743376256154741376562499 rfl
  have hInt7 : (0 : Int) * 4017846300925743376256154741376562500 < (12715680324971274179375827399755314241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12715680324971274179375827399755314240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G021082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G021082P03LogPositive.lo = N3.frac (316684057605) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G021082P03LogPositive.hi = N3.frac (1266736230425) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G021082P03LogValue.lo = N3.frac (316684057605) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G021082P03LogValue.hi = N3.frac (1266736230425) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (316684057605 : Int) * 274877906944 = (316684057605 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G021082P03LogPositive.lo = q11EdgeS001G021082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1266736230425 : Int) * 1099511627776 = (1266736230425 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G021082P03LogPositive.hi = q11EdgeS001G021082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G021082P03AtanMagnitude : Rat := ((1186448412004808693 : Rat) / 72066185500000000)
def q11EdgeS001G021082P03AtanReduced : Rat := ((72066185500000000 : Rat) / 1186448412004808693)
def q11EdgeS001G021082P03AtanRatio : Rat := ((72066185500000000 : Rat) / 1186448412004808693)
def q11EdgeS001G021082P03AtanDown : Rat := ((65220263 : Rat) / 1073741824)
def q11EdgeS001G021082P03AtanUp : Rat := ((66785549313 : Rat) / 1099511627776)
def q11EdgeS001G021082P03AtanIndex : Nat := 0
theorem q11EdgeS001G021082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G021082P03AtanArgument = q11EdgeS001G021082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G021082P03AtanArgument = N3.frac (1186448412004808693) (72066185500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (72066185500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72066185499999999 rfl
  have hInt5 : (0 : Int) * 72066185500000000 ≤ (1186448412004808693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1186448412004808693 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G021082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G021082P03AtanMagnitude = N3.frac (1186448412004808693) (72066185500000000) := rfl
  have hInt8 : (72066185500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (72066185500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1186448412004808693 : Int) * 72066185500000000 = (1186448412004808693 : Int) * 72066185500000000 := rfl
  have hBridge11 : q11EdgeS001G021082P03AtanArgument = q11EdgeS001G021082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G021082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G021082P03AtanMagnitude = q11EdgeS001G021082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G021082P03AtanMagnitude = N3.frac (1186448412004808693) (72066185500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (72066185500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72066185499999999 rfl
  have hInt5 : (1 : Int) * 72066185500000000 < (1186448412004808693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114382226504808692 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G021082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (72066185500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1186448412004808693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1186448412004808693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 72066185500000000 * (1186448412004808693 : Int) = (72066185500000000 : Int) * 1 * (1186448412004808693 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G021082P03AtanMagnitude) = N3.frac (72066185500000000) (1186448412004808693) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G021082P03AtanReduced = N3.frac (72066185500000000) (1186448412004808693) := rfl
  have hInt14 : (1186448412004808693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1186448412004808693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (72066185500000000 : Int) * 1186448412004808693 = (72066185500000000 : Int) * 1186448412004808693 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G021082P03AtanMagnitude) = q11EdgeS001G021082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G021082P03AtanIndex_exact : atIdx q11EdgeS001G021082P03AtanReduced = q11EdgeS001G021082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G021082P03AtanReduced = N3.frac (72066185500000000) (1186448412004808693) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1186448412004808693 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1186448412004808692 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (72066185500000000 : Int) * 8 < (1 : Int) * 1186448412004808693 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 609918928004808692 rfl
  have hBridge13 : q11EdgeS001G021082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G021082P03AtanIndex]
theorem q11EdgeS001G021082P03AtanRatio_exact : (q11EdgeS001G021082P03AtanReduced - (q11EdgeS001G021082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G021082P03AtanReduced * ((q11EdgeS001G021082P03AtanIndex : Rat) / 4)) = q11EdgeS001G021082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G021082P03AtanReduced = N3.frac (72066185500000000) (1186448412004808693) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G021082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G021082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G021082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G021082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1186448412004808693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1186448412004808693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((72066185500000000 : Int) * 1 - (0 : Int) * 1186448412004808693) * (1186448412004808693 : Int) = (72066185500000000 : Int) * 1186448412004808693 * 1 := rfl
  have hBridge16 : (q11EdgeS001G021082P03AtanReduced - ((q11EdgeS001G021082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (72066185500000000) (1186448412004808693) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1186448412004808693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72066185500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1186448412004808693 * 1 := rfl
  have hBridge22 : (q11EdgeS001G021082P03AtanReduced * ((q11EdgeS001G021082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G021082P03AtanReduced * ((q11EdgeS001G021082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1186448412004808693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1186448412004808693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (72066185500000000 : Int) * 1 * (1186448412004808693 : Int) = (72066185500000000 : Int) * 1186448412004808693 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G021082P03AtanReduced - ((q11EdgeS001G021082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G021082P03AtanReduced * ((q11EdgeS001G021082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (72066185500000000) (1186448412004808693) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G021082P03AtanRatio = N3.frac (72066185500000000) (1186448412004808693) := rfl
  have hInt35 : (1186448412004808693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1186448412004808693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (72066185500000000 : Int) * 1186448412004808693 = (72066185500000000 : Int) * 1186448412004808693 := rfl
  have hBridge38 : ((q11EdgeS001G021082P03AtanReduced - ((q11EdgeS001G021082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G021082P03AtanReduced * ((q11EdgeS001G021082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G021082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G021082P03AtanDown_exact : rdn q11EdgeS001G021082P03AtanRatio = q11EdgeS001G021082P03AtanDown := by
  have hBridge1 : q11EdgeS001G021082P03AtanRatio = N3.frac (72066185500000000) (1186448412004808693) := rfl
  have hInt2 : 0 < (1186448412004808693 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (66785549312 : Int) * 1186448412004808693 ≤ (72066185500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 620924700522230784 rfl
  have hInt4 : (72066185500000000 : Int) * 1099511627776 < ((66785549312 : Int)+1) * 1186448412004808693 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 565523711482577908 rfl
  have hBridge5 : (rdn q11EdgeS001G021082P03AtanRatio) = N3.frac (66785549312) 1099511627776 := root129_rdn_cert (66785549312 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G021082P03AtanDown = N3.frac (65220263) (1073741824) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66785549312 : Int) * 1073741824 = (65220263 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G021082P03AtanRatio) = q11EdgeS001G021082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G021082P03AtanUp_exact : rup q11EdgeS001G021082P03AtanRatio = q11EdgeS001G021082P03AtanUp := by
  have hBridge1 : q11EdgeS001G021082P03AtanRatio = N3.frac (72066185500000000) (1186448412004808693) := rfl
  have hInt2 : 0 < (1186448412004808693 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((66785549313 : Int)-1) * 1186448412004808693 < (72066185500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 620924700522230783 rfl
  have hInt4 : (72066185500000000 : Int) * 1099511627776 ≤ (66785549313 : Int) * 1186448412004808693 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 565523711482577909 rfl
  have hBridge5 : (rup q11EdgeS001G021082P03AtanRatio) = N3.frac (66785549313) 1099511627776 := root129_rup_cert (66785549313 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G021082P03AtanUp = N3.frac (66785549313) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66785549313 : Int) * 1099511627776 = (66785549313 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G021082P03AtanRatio) = q11EdgeS001G021082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G021082P03AtanH0 : Rat := ((7049668297629809067506835774035708169502660756236990397537520878498315683999584476690678185013 : Rat) / (3465 * 2 ^ 300))
def q11EdgeS001G021082P03AtanH1 : Rat := ((2036202737312141229708070367387609451917574433168345737921406217572079452283 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G021082P03AtanH2 : Rat := ((1059228630466634807816847318378303978780706905209509984213 : Rat) / (3465 * 2 ^ 180))
def q11EdgeS001G021082P03AtanH3 : Rat := ((131217090998723597699810706614257251679 : Rat) / (693 * 2 ^ 120))
def q11EdgeS001G021082P03AtanH4 : Rat := ((12643853406323214215 : Rat) / 114139228956077850624)
def q11EdgeS001G021082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G021082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G021082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G021082P03AtanP1 : Rat := ((4253682705789169 : Rat) / 1152921504606846976)
def q11EdgeS001G021082P03AtanP2 : Rat := ((18093816561529866078867077710561 : Rat) / (1 * 2 ^ 120))
def q11EdgeS001G021082P03AtanP3 : Rat := ((76965354589501238802689017334897774397270713809 : Rat) / (1 * 2 ^ 180))
def q11EdgeS001G021082P03AtanP4 : Rat := ((327386197762292465987115283655579145017826176255667705290934721 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G021082P03AtanP5 : Rat := ((1392597007535536202023063618017491967208203860929588241912595043318441967836849 : Rat) / (1 * 2 ^ 300))
def q11EdgeS001G021082P03AtanP6 : Rat := ((5923665807087659403286703292090071060757210015620145760120903880714303123874342382312383288481 : Rat) / (1 * 2 ^ 360))
theorem q11EdgeS001G021082P03AtanH6_exact : hsum (-q11EdgeS001G021082P03AtanDown ^ 2) 6 0 = q11EdgeS001G021082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G021082P03AtanDown = N3.frac (65220263) (1073741824) := rfl
  have hInt2 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152921504606846976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65220263 : Int) * (65220263 : Int) * (1152921504606846976 : Int) = (4253682705789169 : Int) * 1073741824 * 1073741824 := rfl
  have hBridge6 : (q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanDown) = N3.frac (4253682705789169) (1152921504606846976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P03AtanDown ^ 2) = (q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanDown) := pow_two q11EdgeS001G021082P03AtanDown
  have hBridge8 : (q11EdgeS001G021082P03AtanDown ^ 2) = N3.frac (4253682705789169) (1152921504606846976) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P03AtanDown ^ 2)) = N3.frac (-4253682705789169) (1152921504606846976) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4253682705789169) (1152921504606846976))
  have hBridge10 : q11EdgeS001G021082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G021082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G021082P03AtanH5_exact : hsum (-q11EdgeS001G021082P03AtanDown ^ 2) 5 1 = q11EdgeS001G021082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G021082P03AtanDown = N3.frac (65220263) (1073741824) := rfl
  have hInt2 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152921504606846976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65220263 : Int) * (65220263 : Int) * (1152921504606846976 : Int) = (4253682705789169 : Int) * 1073741824 * 1073741824 := rfl
  have hBridge6 : (q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanDown) = N3.frac (4253682705789169) (1152921504606846976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P03AtanDown ^ 2) = (q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanDown) := pow_two q11EdgeS001G021082P03AtanDown
  have hBridge8 : (q11EdgeS001G021082P03AtanDown ^ 2) = N3.frac (4253682705789169) (1152921504606846976) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P03AtanDown ^ 2)) = N3.frac (-4253682705789169) (1152921504606846976) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4253682705789169) (1152921504606846976))
  have hBridge10 : q11EdgeS001G021082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (1152921504606846976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4253682705789169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1152921504606846976 * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P03AtanDown ^ 2)) * q11EdgeS001G021082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G021082P03AtanDown ^ 2)) * q11EdgeS001G021082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G021082P03AtanDown ^ 2)) * q11EdgeS001G021082P03AtanH6)) = q11EdgeS001G021082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P03AtanDown ^ 2) 5 0 q11EdgeS001G021082P03AtanH6 q11EdgeS001G021082P03AtanH5 q11EdgeS001G021082P03AtanH6_exact hBridge33
theorem q11EdgeS001G021082P03AtanH4_exact : hsum (-q11EdgeS001G021082P03AtanDown ^ 2) 4 2 = q11EdgeS001G021082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G021082P03AtanDown = N3.frac (65220263) (1073741824) := rfl
  have hInt2 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152921504606846976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65220263 : Int) * (65220263 : Int) * (1152921504606846976 : Int) = (4253682705789169 : Int) * 1073741824 * 1073741824 := rfl
  have hBridge6 : (q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanDown) = N3.frac (4253682705789169) (1152921504606846976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P03AtanDown ^ 2) = (q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanDown) := pow_two q11EdgeS001G021082P03AtanDown
  have hBridge8 : (q11EdgeS001G021082P03AtanDown ^ 2) = N3.frac (4253682705789169) (1152921504606846976) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P03AtanDown ^ 2)) = N3.frac (-4253682705789169) (1152921504606846976) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4253682705789169) (1152921504606846976))
  have hBridge10 : q11EdgeS001G021082P03AtanH4 = N3.frac (12643853406323214215) (114139228956077850624) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (1152921504606846976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12682136550675316736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4253682705789169 : Int) * (1 : Int) * (12682136550675316736 : Int) = (-4253682705789169 : Int) * 1152921504606846976 * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P03AtanDown ^ 2)) * q11EdgeS001G021082P03AtanH5) = N3.frac (-4253682705789169) (12682136550675316736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12682136550675316736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (114139228956077850624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 12682136550675316736 + (-4253682705789169 : Int) * 9) * (114139228956077850624 : Int) = (12643853406323214215 : Int) * 9 * 12682136550675316736 := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G021082P03AtanDown ^ 2)) * q11EdgeS001G021082P03AtanH5)) = N3.frac (12643853406323214215) (114139228956077850624) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (114139228956077850624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114139228956077850624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12643853406323214215 : Int) * 114139228956077850624 = (12643853406323214215 : Int) * 114139228956077850624 := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G021082P03AtanDown ^ 2)) * q11EdgeS001G021082P03AtanH5)) = q11EdgeS001G021082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P03AtanDown ^ 2) 4 1 q11EdgeS001G021082P03AtanH5 q11EdgeS001G021082P03AtanH4 q11EdgeS001G021082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cdf40cd242d29131 : q11EdgeS001G021082P03AtanH3 = N3.frac (131217090998723597699810706614257251679) (((693 * 2 ^ 120 : Nat) : Int)) := by simp only [q11EdgeS001G021082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P03AtanH3_exact : hsum (-q11EdgeS001G021082P03AtanDown ^ 2) 3 3 = q11EdgeS001G021082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G021082P03AtanDown = N3.frac (65220263) (1073741824) := rfl
  have hInt2 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152921504606846976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65220263 : Int) * (65220263 : Int) * (1152921504606846976 : Int) = (4253682705789169 : Int) * 1073741824 * 1073741824 := rfl
  have hBridge6 : (q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanDown) = N3.frac (4253682705789169) (1152921504606846976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P03AtanDown ^ 2) = (q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanDown) := pow_two q11EdgeS001G021082P03AtanDown
  have hBridge8 : (q11EdgeS001G021082P03AtanDown ^ 2) = N3.frac (4253682705789169) (1152921504606846976) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P03AtanDown ^ 2)) = N3.frac (-4253682705789169) (1152921504606846976) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4253682705789169) (1152921504606846976))
  have hBridge10 : q11EdgeS001G021082P03AtanH3 = N3.frac (131217090998723597699810706614257251679) (((693 * 2 ^ 120 : Nat) : Int)) := root158SharedFracBridge_cdf40cd242d29131
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P03AtanH4 = N3.frac (12643853406323214215) (114139228956077850624) := rfl
  have hInt20 : (1152921504606846976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (114139228956077850624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((99 * 2 ^ 120 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 120 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4253682705789169 : Int) * (12643853406323214215 : Int) * (((99 * 2 ^ 120 : Nat) : Int) : Int) = (-53782940569010531095170336213837335 : Int) * 1152921504606846976 * 114139228956077850624 := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P03AtanDown ^ 2)) * q11EdgeS001G021082P03AtanH4) = N3.frac (-53782940569010531095170336213837335) (((99 * 2 ^ 120 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 120 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 120 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 120 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 120 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 120 : Nat) : Int) + (-53782940569010531095170336213837335 : Int) * 7) * (((693 * 2 ^ 120 : Nat) : Int) : Int) = (131217090998723597699810706614257251679 : Int) * 7 * ((99 * 2 ^ 120 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G021082P03AtanDown ^ 2)) * q11EdgeS001G021082P03AtanH4)) = N3.frac (131217090998723597699810706614257251679) (((693 * 2 ^ 120 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 120 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 120 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 120 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 120 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (131217090998723597699810706614257251679 : Int) * ((693 * 2 ^ 120 : Nat) : Int) = (131217090998723597699810706614257251679 : Int) * ((693 * 2 ^ 120 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G021082P03AtanDown ^ 2)) * q11EdgeS001G021082P03AtanH4)) = q11EdgeS001G021082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P03AtanDown ^ 2) 3 2 q11EdgeS001G021082P03AtanH4 q11EdgeS001G021082P03AtanH3 q11EdgeS001G021082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b7b0958d2835a760 : q11EdgeS001G021082P03AtanH2 = N3.frac (1059228630466634807816847318378303978780706905209509984213) (((3465 * 2 ^ 180 : Nat) : Int)) := by simp only [q11EdgeS001G021082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P03AtanH2_exact : hsum (-q11EdgeS001G021082P03AtanDown ^ 2) 2 4 = q11EdgeS001G021082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G021082P03AtanDown = N3.frac (65220263) (1073741824) := rfl
  have hInt2 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152921504606846976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65220263 : Int) * (65220263 : Int) * (1152921504606846976 : Int) = (4253682705789169 : Int) * 1073741824 * 1073741824 := rfl
  have hBridge6 : (q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanDown) = N3.frac (4253682705789169) (1152921504606846976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P03AtanDown ^ 2) = (q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanDown) := pow_two q11EdgeS001G021082P03AtanDown
  have hBridge8 : (q11EdgeS001G021082P03AtanDown ^ 2) = N3.frac (4253682705789169) (1152921504606846976) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P03AtanDown ^ 2)) = N3.frac (-4253682705789169) (1152921504606846976) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4253682705789169) (1152921504606846976))
  have hBridge10 : q11EdgeS001G021082P03AtanH2 = N3.frac (1059228630466634807816847318378303978780706905209509984213) (((3465 * 2 ^ 180 : Nat) : Int)) := root158SharedFracBridge_b7b0958d2835a760
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P03AtanH3 = N3.frac (131217090998723597699810706614257251679) (((693 * 2 ^ 120 : Nat) : Int)) := root158SharedFracBridge_cdf40cd242d29131
  have hInt20 : (1152921504606846976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (((693 * 2 ^ 120 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 120 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 180 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 180 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4253682705789169 : Int) * (131217090998723597699810706614257251679 : Int) * (((693 * 2 ^ 180 : Nat) : Int) : Int) = (-558155870685234205097434287372057093415861292745264751 : Int) * 1152921504606846976 * ((693 * 2 ^ 120 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P03AtanDown ^ 2)) * q11EdgeS001G021082P03AtanH3) = N3.frac (-558155870685234205097434287372057093415861292745264751) (((693 * 2 ^ 180 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 180 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 180 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 180 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 180 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 180 : Nat) : Int) + (-558155870685234205097434287372057093415861292745264751 : Int) * 5) * (((3465 * 2 ^ 180 : Nat) : Int) : Int) = (1059228630466634807816847318378303978780706905209509984213 : Int) * 5 * ((693 * 2 ^ 180 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G021082P03AtanDown ^ 2)) * q11EdgeS001G021082P03AtanH3)) = N3.frac (1059228630466634807816847318378303978780706905209509984213) (((3465 * 2 ^ 180 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 180 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 180 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 180 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 180 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1059228630466634807816847318378303978780706905209509984213 : Int) * ((3465 * 2 ^ 180 : Nat) : Int) = (1059228630466634807816847318378303978780706905209509984213 : Int) * ((3465 * 2 ^ 180 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G021082P03AtanDown ^ 2)) * q11EdgeS001G021082P03AtanH3)) = q11EdgeS001G021082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P03AtanDown ^ 2) 2 3 q11EdgeS001G021082P03AtanH3 q11EdgeS001G021082P03AtanH2 q11EdgeS001G021082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9d93d6d2001a53e6 : q11EdgeS001G021082P03AtanH1 = N3.frac (2036202737312141229708070367387609451917574433168345737921406217572079452283) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G021082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P03AtanH1_exact : hsum (-q11EdgeS001G021082P03AtanDown ^ 2) 1 5 = q11EdgeS001G021082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G021082P03AtanDown = N3.frac (65220263) (1073741824) := rfl
  have hInt2 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152921504606846976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65220263 : Int) * (65220263 : Int) * (1152921504606846976 : Int) = (4253682705789169 : Int) * 1073741824 * 1073741824 := rfl
  have hBridge6 : (q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanDown) = N3.frac (4253682705789169) (1152921504606846976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P03AtanDown ^ 2) = (q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanDown) := pow_two q11EdgeS001G021082P03AtanDown
  have hBridge8 : (q11EdgeS001G021082P03AtanDown ^ 2) = N3.frac (4253682705789169) (1152921504606846976) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P03AtanDown ^ 2)) = N3.frac (-4253682705789169) (1152921504606846976) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4253682705789169) (1152921504606846976))
  have hBridge10 : q11EdgeS001G021082P03AtanH1 = N3.frac (2036202737312141229708070367387609451917574433168345737921406217572079452283) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9d93d6d2001a53e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P03AtanH2 = N3.frac (1059228630466634807816847318378303978780706905209509984213) (((3465 * 2 ^ 180 : Nat) : Int)) := root158SharedFracBridge_b7b0958d2835a760
  have hInt20 : (1152921504606846976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (((3465 * 2 ^ 180 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 180 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4253682705789169 : Int) * (1059228630466634807816847318378303978780706905209509984213 : Int) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (-4505622506892670960638245970461433863169467722994158709048944920896388997 : Int) * 1152921504606846976 * ((3465 * 2 ^ 180 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P03AtanDown ^ 2)) * q11EdgeS001G021082P03AtanH2) = N3.frac (-4505622506892670960638245970461433863169467722994158709048944920896388997) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) + (-4505622506892670960638245970461433863169467722994158709048944920896388997 : Int) * 3) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (2036202737312141229708070367387609451917574433168345737921406217572079452283 : Int) * 3 * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G021082P03AtanDown ^ 2)) * q11EdgeS001G021082P03AtanH2)) = N3.frac (2036202737312141229708070367387609451917574433168345737921406217572079452283) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2036202737312141229708070367387609451917574433168345737921406217572079452283 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (2036202737312141229708070367387609451917574433168345737921406217572079452283 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G021082P03AtanDown ^ 2)) * q11EdgeS001G021082P03AtanH2)) = q11EdgeS001G021082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P03AtanDown ^ 2) 1 4 q11EdgeS001G021082P03AtanH2 q11EdgeS001G021082P03AtanH1 q11EdgeS001G021082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d318820834dbe440 : q11EdgeS001G021082P03AtanH0 = N3.frac (7049668297629809067506835774035708169502660756236990397537520878498315683999584476690678185013) (((3465 * 2 ^ 300 : Nat) : Int)) := by simp only [q11EdgeS001G021082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P03AtanH0_exact : hsum (-q11EdgeS001G021082P03AtanDown ^ 2) 0 6 = q11EdgeS001G021082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G021082P03AtanDown = N3.frac (65220263) (1073741824) := rfl
  have hInt2 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152921504606846976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65220263 : Int) * (65220263 : Int) * (1152921504606846976 : Int) = (4253682705789169 : Int) * 1073741824 * 1073741824 := rfl
  have hBridge6 : (q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanDown) = N3.frac (4253682705789169) (1152921504606846976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P03AtanDown ^ 2) = (q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanDown) := pow_two q11EdgeS001G021082P03AtanDown
  have hBridge8 : (q11EdgeS001G021082P03AtanDown ^ 2) = N3.frac (4253682705789169) (1152921504606846976) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P03AtanDown ^ 2)) = N3.frac (-4253682705789169) (1152921504606846976) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4253682705789169) (1152921504606846976))
  have hBridge10 : q11EdgeS001G021082P03AtanH0 = N3.frac (7049668297629809067506835774035708169502660756236990397537520878498315683999584476690678185013) (((3465 * 2 ^ 300 : Nat) : Int)) := root158SharedFracBridge_d318820834dbe440
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P03AtanH1 = N3.frac (2036202737312141229708070367387609451917574433168345737921406217572079452283) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9d93d6d2001a53e6
  have hInt20 : (1152921504606846976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 300 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 300 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4253682705789169 : Int) * (2036202737312141229708070367387609451917574433168345737921406217572079452283 : Int) * (((3465 * 2 ^ 300 : Nat) : Int) : Int) = (-8661360369185221413328536302787158540677227815478710916705778514615519680377210234793722827 : Int) * 1152921504606846976 * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P03AtanDown ^ 2)) * q11EdgeS001G021082P03AtanH1) = N3.frac (-8661360369185221413328536302787158540677227815478710916705778514615519680377210234793722827) (((3465 * 2 ^ 300 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 300 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 300 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 300 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 300 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 300 : Nat) : Int) + (-8661360369185221413328536302787158540677227815478710916705778514615519680377210234793722827 : Int) * 1) * (((3465 * 2 ^ 300 : Nat) : Int) : Int) = (7049668297629809067506835774035708169502660756236990397537520878498315683999584476690678185013 : Int) * 1 * ((3465 * 2 ^ 300 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G021082P03AtanDown ^ 2)) * q11EdgeS001G021082P03AtanH1)) = N3.frac (7049668297629809067506835774035708169502660756236990397537520878498315683999584476690678185013) (((3465 * 2 ^ 300 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 300 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 300 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 300 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 300 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7049668297629809067506835774035708169502660756236990397537520878498315683999584476690678185013 : Int) * ((3465 * 2 ^ 300 : Nat) : Int) = (7049668297629809067506835774035708169502660756236990397537520878498315683999584476690678185013 : Int) * ((3465 * 2 ^ 300 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G021082P03AtanDown ^ 2)) * q11EdgeS001G021082P03AtanH1)) = q11EdgeS001G021082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P03AtanDown ^ 2) 0 5 q11EdgeS001G021082P03AtanH1 q11EdgeS001G021082P03AtanH0 q11EdgeS001G021082P03AtanH1_exact hBridge33
theorem q11EdgeS001G021082P03AtanP0_exact : (q11EdgeS001G021082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G021082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G021082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G021082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G021082P03AtanP1_exact : (q11EdgeS001G021082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G021082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G021082P03AtanP1 = N3.frac (4253682705789169) (1152921504606846976) := rfl
  have hBridge2 : q11EdgeS001G021082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G021082P03AtanDown = N3.frac (65220263) (1073741824) := rfl
  have hInt4 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152921504606846976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (65220263 : Int) * (65220263 : Int) * (1152921504606846976 : Int) = (4253682705789169 : Int) * 1073741824 * 1073741824 := rfl
  have hBridge8 : (q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanDown) = N3.frac (4253682705789169) (1152921504606846976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P03AtanDown ^ 2) = (q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanDown) := pow_two q11EdgeS001G021082P03AtanDown
  have hBridge10 : (q11EdgeS001G021082P03AtanDown ^ 2) = N3.frac (4253682705789169) (1152921504606846976) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152921504606846976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1152921504606846976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4253682705789169 : Int) * (1152921504606846976 : Int) = (4253682705789169 : Int) * 1 * 1152921504606846976 := rfl
  have hBridge15 : (q11EdgeS001G021082P03AtanP0 * (q11EdgeS001G021082P03AtanDown ^ 2)) = N3.frac (4253682705789169) (1152921504606846976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1152921504606846976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1152921504606846976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4253682705789169 : Int) * 1152921504606846976 = (4253682705789169 : Int) * 1152921504606846976 := rfl
  have hBridge19 : (q11EdgeS001G021082P03AtanP0 * (q11EdgeS001G021082P03AtanDown ^ 2)) = q11EdgeS001G021082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P03AtanDown ^ 2) 0 q11EdgeS001G021082P03AtanP0 q11EdgeS001G021082P03AtanP1 q11EdgeS001G021082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_55df0a032010693a : q11EdgeS001G021082P03AtanP2 = N3.frac (18093816561529866078867077710561) (((1 * 2 ^ 120 : Nat) : Int)) := by simp only [q11EdgeS001G021082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P03AtanP2_exact : (q11EdgeS001G021082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G021082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G021082P03AtanP2 = N3.frac (18093816561529866078867077710561) (((1 * 2 ^ 120 : Nat) : Int)) := root158SharedFracBridge_55df0a032010693a
  have hBridge2 : q11EdgeS001G021082P03AtanP1 = N3.frac (4253682705789169) (1152921504606846976) := rfl
  have hBridge3 : q11EdgeS001G021082P03AtanDown = N3.frac (65220263) (1073741824) := rfl
  have hInt4 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152921504606846976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (65220263 : Int) * (65220263 : Int) * (1152921504606846976 : Int) = (4253682705789169 : Int) * 1073741824 * 1073741824 := rfl
  have hBridge8 : (q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanDown) = N3.frac (4253682705789169) (1152921504606846976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P03AtanDown ^ 2) = (q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanDown) := pow_two q11EdgeS001G021082P03AtanDown
  have hBridge10 : (q11EdgeS001G021082P03AtanDown ^ 2) = N3.frac (4253682705789169) (1152921504606846976) := hBridge9.trans hBridge8
  have hInt11 : (1152921504606846976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152921504606846976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 120 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 120 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4253682705789169 : Int) * (4253682705789169 : Int) * (((1 * 2 ^ 120 : Nat) : Int) : Int) = (18093816561529866078867077710561 : Int) * 1152921504606846976 * 1152921504606846976 := rfl
  have hBridge15 : (q11EdgeS001G021082P03AtanP1 * (q11EdgeS001G021082P03AtanDown ^ 2)) = N3.frac (18093816561529866078867077710561) (((1 * 2 ^ 120 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 120 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 120 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 120 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 120 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18093816561529866078867077710561 : Int) * ((1 * 2 ^ 120 : Nat) : Int) = (18093816561529866078867077710561 : Int) * ((1 * 2 ^ 120 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P03AtanP1 * (q11EdgeS001G021082P03AtanDown ^ 2)) = q11EdgeS001G021082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P03AtanDown ^ 2) 1 q11EdgeS001G021082P03AtanP1 q11EdgeS001G021082P03AtanP2 q11EdgeS001G021082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4c8ca06420cf73f7 : q11EdgeS001G021082P03AtanP3 = N3.frac (76965354589501238802689017334897774397270713809) (((1 * 2 ^ 180 : Nat) : Int)) := by simp only [q11EdgeS001G021082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P03AtanP3_exact : (q11EdgeS001G021082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G021082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G021082P03AtanP3 = N3.frac (76965354589501238802689017334897774397270713809) (((1 * 2 ^ 180 : Nat) : Int)) := root158SharedFracBridge_4c8ca06420cf73f7
  have hBridge2 : q11EdgeS001G021082P03AtanP2 = N3.frac (18093816561529866078867077710561) (((1 * 2 ^ 120 : Nat) : Int)) := root158SharedFracBridge_55df0a032010693a
  have hBridge3 : q11EdgeS001G021082P03AtanDown = N3.frac (65220263) (1073741824) := rfl
  have hInt4 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152921504606846976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (65220263 : Int) * (65220263 : Int) * (1152921504606846976 : Int) = (4253682705789169 : Int) * 1073741824 * 1073741824 := rfl
  have hBridge8 : (q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanDown) = N3.frac (4253682705789169) (1152921504606846976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P03AtanDown ^ 2) = (q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanDown) := pow_two q11EdgeS001G021082P03AtanDown
  have hBridge10 : (q11EdgeS001G021082P03AtanDown ^ 2) = N3.frac (4253682705789169) (1152921504606846976) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 120 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 120 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1152921504606846976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 180 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 180 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18093816561529866078867077710561 : Int) * (4253682705789169 : Int) * (((1 * 2 ^ 180 : Nat) : Int) : Int) = (76965354589501238802689017334897774397270713809 : Int) * ((1 * 2 ^ 120 : Nat) : Int) * 1152921504606846976 := rfl
  have hBridge15 : (q11EdgeS001G021082P03AtanP2 * (q11EdgeS001G021082P03AtanDown ^ 2)) = N3.frac (76965354589501238802689017334897774397270713809) (((1 * 2 ^ 180 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 180 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 180 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 180 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 180 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76965354589501238802689017334897774397270713809 : Int) * ((1 * 2 ^ 180 : Nat) : Int) = (76965354589501238802689017334897774397270713809 : Int) * ((1 * 2 ^ 180 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P03AtanP2 * (q11EdgeS001G021082P03AtanDown ^ 2)) = q11EdgeS001G021082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P03AtanDown ^ 2) 2 q11EdgeS001G021082P03AtanP2 q11EdgeS001G021082P03AtanP3 q11EdgeS001G021082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8ce0c214cdd52b98 : q11EdgeS001G021082P03AtanP4 = N3.frac (327386197762292465987115283655579145017826176255667705290934721) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G021082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P03AtanP4_exact : (q11EdgeS001G021082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G021082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G021082P03AtanP4 = N3.frac (327386197762292465987115283655579145017826176255667705290934721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8ce0c214cdd52b98
  have hBridge2 : q11EdgeS001G021082P03AtanP3 = N3.frac (76965354589501238802689017334897774397270713809) (((1 * 2 ^ 180 : Nat) : Int)) := root158SharedFracBridge_4c8ca06420cf73f7
  have hBridge3 : q11EdgeS001G021082P03AtanDown = N3.frac (65220263) (1073741824) := rfl
  have hInt4 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152921504606846976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (65220263 : Int) * (65220263 : Int) * (1152921504606846976 : Int) = (4253682705789169 : Int) * 1073741824 * 1073741824 := rfl
  have hBridge8 : (q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanDown) = N3.frac (4253682705789169) (1152921504606846976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P03AtanDown ^ 2) = (q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanDown) := pow_two q11EdgeS001G021082P03AtanDown
  have hBridge10 : (q11EdgeS001G021082P03AtanDown ^ 2) = N3.frac (4253682705789169) (1152921504606846976) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 180 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 180 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1152921504606846976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76965354589501238802689017334897774397270713809 : Int) * (4253682705789169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (327386197762292465987115283655579145017826176255667705290934721 : Int) * ((1 * 2 ^ 180 : Nat) : Int) * 1152921504606846976 := rfl
  have hBridge15 : (q11EdgeS001G021082P03AtanP3 * (q11EdgeS001G021082P03AtanDown ^ 2)) = N3.frac (327386197762292465987115283655579145017826176255667705290934721) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (327386197762292465987115283655579145017826176255667705290934721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (327386197762292465987115283655579145017826176255667705290934721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P03AtanP3 * (q11EdgeS001G021082P03AtanDown ^ 2)) = q11EdgeS001G021082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P03AtanDown ^ 2) 3 q11EdgeS001G021082P03AtanP3 q11EdgeS001G021082P03AtanP4 q11EdgeS001G021082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b637e7eded5c47bd : q11EdgeS001G021082P03AtanP5 = N3.frac (1392597007535536202023063618017491967208203860929588241912595043318441967836849) (((1 * 2 ^ 300 : Nat) : Int)) := by simp only [q11EdgeS001G021082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P03AtanP5_exact : (q11EdgeS001G021082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G021082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G021082P03AtanP5 = N3.frac (1392597007535536202023063618017491967208203860929588241912595043318441967836849) (((1 * 2 ^ 300 : Nat) : Int)) := root158SharedFracBridge_b637e7eded5c47bd
  have hBridge2 : q11EdgeS001G021082P03AtanP4 = N3.frac (327386197762292465987115283655579145017826176255667705290934721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8ce0c214cdd52b98
  have hBridge3 : q11EdgeS001G021082P03AtanDown = N3.frac (65220263) (1073741824) := rfl
  have hInt4 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152921504606846976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (65220263 : Int) * (65220263 : Int) * (1152921504606846976 : Int) = (4253682705789169 : Int) * 1073741824 * 1073741824 := rfl
  have hBridge8 : (q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanDown) = N3.frac (4253682705789169) (1152921504606846976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P03AtanDown ^ 2) = (q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanDown) := pow_two q11EdgeS001G021082P03AtanDown
  have hBridge10 : (q11EdgeS001G021082P03AtanDown ^ 2) = N3.frac (4253682705789169) (1152921504606846976) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1152921504606846976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 300 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 300 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (327386197762292465987115283655579145017826176255667705290934721 : Int) * (4253682705789169 : Int) * (((1 * 2 ^ 300 : Nat) : Int) : Int) = (1392597007535536202023063618017491967208203860929588241912595043318441967836849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * 1152921504606846976 := rfl
  have hBridge15 : (q11EdgeS001G021082P03AtanP4 * (q11EdgeS001G021082P03AtanDown ^ 2)) = N3.frac (1392597007535536202023063618017491967208203860929588241912595043318441967836849) (((1 * 2 ^ 300 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 300 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 300 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 300 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 300 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1392597007535536202023063618017491967208203860929588241912595043318441967836849 : Int) * ((1 * 2 ^ 300 : Nat) : Int) = (1392597007535536202023063618017491967208203860929588241912595043318441967836849 : Int) * ((1 * 2 ^ 300 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P03AtanP4 * (q11EdgeS001G021082P03AtanDown ^ 2)) = q11EdgeS001G021082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P03AtanDown ^ 2) 4 q11EdgeS001G021082P03AtanP4 q11EdgeS001G021082P03AtanP5 q11EdgeS001G021082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_decbc98e1d6a8b46 : q11EdgeS001G021082P03AtanP6 = N3.frac (5923665807087659403286703292090071060757210015620145760120903880714303123874342382312383288481) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS001G021082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P03AtanP6_exact : (q11EdgeS001G021082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G021082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G021082P03AtanP6 = N3.frac (5923665807087659403286703292090071060757210015620145760120903880714303123874342382312383288481) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_decbc98e1d6a8b46
  have hBridge2 : q11EdgeS001G021082P03AtanP5 = N3.frac (1392597007535536202023063618017491967208203860929588241912595043318441967836849) (((1 * 2 ^ 300 : Nat) : Int)) := root158SharedFracBridge_b637e7eded5c47bd
  have hBridge3 : q11EdgeS001G021082P03AtanDown = N3.frac (65220263) (1073741824) := rfl
  have hInt4 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152921504606846976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (65220263 : Int) * (65220263 : Int) * (1152921504606846976 : Int) = (4253682705789169 : Int) * 1073741824 * 1073741824 := rfl
  have hBridge8 : (q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanDown) = N3.frac (4253682705789169) (1152921504606846976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P03AtanDown ^ 2) = (q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanDown) := pow_two q11EdgeS001G021082P03AtanDown
  have hBridge10 : (q11EdgeS001G021082P03AtanDown ^ 2) = N3.frac (4253682705789169) (1152921504606846976) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 300 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 300 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1152921504606846976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1392597007535536202023063618017491967208203860929588241912595043318441967836849 : Int) * (4253682705789169 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (5923665807087659403286703292090071060757210015620145760120903880714303123874342382312383288481 : Int) * ((1 * 2 ^ 300 : Nat) : Int) * 1152921504606846976 := rfl
  have hBridge15 : (q11EdgeS001G021082P03AtanP5 * (q11EdgeS001G021082P03AtanDown ^ 2)) = N3.frac (5923665807087659403286703292090071060757210015620145760120903880714303123874342382312383288481) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5923665807087659403286703292090071060757210015620145760120903880714303123874342382312383288481 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (5923665807087659403286703292090071060757210015620145760120903880714303123874342382312383288481 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P03AtanP5 * (q11EdgeS001G021082P03AtanDown ^ 2)) = q11EdgeS001G021082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P03AtanDown ^ 2) 5 q11EdgeS001G021082P03AtanP5 q11EdgeS001G021082P03AtanP6 q11EdgeS001G021082P03AtanP5_exact hBridge19
def q11EdgeS001G021082P03AtanSeries : QI := ⟨((6891191533888288404638300905997178215487690289500890640803764700447396931698221731687828962789521115857903706867944269377 : Rat) / (45045 * 2 ^ 390)), ((6891191533991601727152853783423051276614814869395234010671169332977657614770827555140054534555925747951839902961132493247 : Rat) / (45045 * 2 ^ 390))⟩
def q11EdgeS001G021082P03AtanShifted : QI := ⟨((6891191533888288404638300905997178215487690289500890640803764700447396931698221731687828962789521115857903706867944269377 : Rat) / (45045 * 2 ^ 390)), ((6891191533991601727152853783423051276614814869395234010671169332977657614770827555140054534555925747951839902961132493247 : Rat) / (45045 * 2 ^ 390))⟩
def q11EdgeS001G021082P03AtanPositive : QI := ⟨((3271818839175457126619615563002099104345758856723675639796270526227256000089410660739161253716601795923222665861891504125445110953799293 : Rat) / (859165191650390625 * 2 ^ 390)), ((3271818839177427671874942962361672118457937651117479302605630000910454124355521647523111775255707669502841234198332569949626535256920451 : Rat) / (859165191650390625 * 2 ^ 390))⟩
def q11EdgeS001G021082P03AtanValue : QI := ⟨((12971915861 : Rat) / 8589934592), ((830202615105 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_b5a19bc1bf929d7e : q11EdgeS001G021082P03AtanSeries.lo = N3.frac (6891191533888288404638300905997178215487690289500890640803764700447396931698221731687828962789521115857903706867944269377) (((45045 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G021082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_22604f893bd5ee83 : q11EdgeS001G021082P03AtanSeries.hi = N3.frac (6891191533991601727152853783423051276614814869395234010671169332977657614770827555140054534555925747951839902961132493247) (((45045 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G021082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P03AtanSeries_exact : atser q11EdgeS001G021082P03AtanRatio = q11EdgeS001G021082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G021082P03AtanRatio q11EdgeS001G021082P03AtanDown q11EdgeS001G021082P03AtanUp q11EdgeS001G021082P03AtanH0 q11EdgeS001G021082P03AtanP6 q11EdgeS001G021082P03AtanSeries
    q11EdgeS001G021082P03AtanDown_exact q11EdgeS001G021082P03AtanUp_exact q11EdgeS001G021082P03AtanH0_exact q11EdgeS001G021082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P03AtanDown = N3.frac (65220263) (1073741824) := rfl
  have hBridge5 : q11EdgeS001G021082P03AtanUp = N3.frac (66785549313) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G021082P03AtanH0 = N3.frac (7049668297629809067506835774035708169502660756236990397537520878498315683999584476690678185013) (((3465 * 2 ^ 300 : Nat) : Int)) := root158SharedFracBridge_d318820834dbe440
  have hBridge7 : q11EdgeS001G021082P03AtanP6 = N3.frac (5923665807087659403286703292090071060757210015620145760120903880714303123874342382312383288481) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_decbc98e1d6a8b46
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1073741824 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1073741823 rfl
  have hInt10 : (0 : Int) * 1073741824 ≤ (65220263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65220263 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G021082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 300 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 300 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (65220263 : Int) * (7049668297629809067506835774035708169502660756236990397537520878498315683999584476690678185013 : Int) * (((3465 * 2 ^ 330 : Nat) : Int) : Int) = (459781220434178424022580583480417458206212113721555404055871664063651193967477791460483400874910518419 : Int) * 1073741824 * ((3465 * 2 ^ 300 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanH0) = N3.frac (459781220434178424022580583480417458206212113721555404055871664063651193967477791460483400874910518419) (((3465 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (65220263 : Int) * (5923665807087659403286703292090071060757210015620145760120903880714303123874342382312383288481 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (386343041862364410336781853113080254271274216364980014573420262897907477600806189126460186231535690503 : Int) * 1073741824 * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanP6) = N3.frac (386343041862364410336781853113080254271274216364980014573420262897907477600806189126460186231535690503) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (386343041862364410336781853113080254271274216364980014573420262897907477600806189126460186231535690503 : Int) * 1 * (((13 * 2 ^ 390 : Nat) : Int) : Int) = (386343041862364410336781853113080254271274216364980014573420262897907477600806189126460186231535690503 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanP6) / (13 : Rat)) = N3.frac (386343041862364410336781853113080254271274216364980014573420262897907477600806189126460186231535690503) (((13 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((459781220434178424022580583480417458206212113721555404055871664063651193967477791460483400874910518419 : Int) * ((13 * 2 ^ 390 : Nat) : Int) - (386343041862364410336781853113080254271274216364980014573420262897907477600806189126460186231535690503 : Int) * ((3465 * 2 ^ 330 : Nat) : Int)) * (((45045 * 2 ^ 390 : Nat) : Int) : Int) = (6891191533888288404638300905997178215487690289500890640803764700447396931698221731687828962789521115857903706867944269377 : Int) * ((3465 * 2 ^ 330 : Nat) : Int) * ((13 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanH0) - ((q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanP6) / (13 : Rat))) = N3.frac (6891191533888288404638300905997178215487690289500890640803764700447396931698221731687828962789521115857903706867944269377) (((45045 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((459781220434178424022580583480417458206212113721555404055871664063651193967477791460483400874910518419 : Int) * ((13 * 2 ^ 390 : Nat) : Int) + (386343041862364410336781853113080254271274216364980014573420262897907477600806189126460186231535690503 : Int) * ((3465 * 2 ^ 330 : Nat) : Int)) * (((45045 * 2 ^ 390 : Nat) : Int) : Int) = (6891191533888291081995581012182541849385932363147052740734084109758897925500643614186648736376411762226994291410279455167 : Int) * ((3465 * 2 ^ 330 : Nat) : Int) * ((13 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanH0) + ((q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanP6) / (13 : Rat))) = N3.frac (6891191533888291081995581012182541849385932363147052740734084109758897925500643614186648736376411762226994291410279455167) (((45045 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((66785549313 : Int) * 1073741824 - (65220263 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 1073741824 := rfl
  have hBridge43 : (q11EdgeS001G021082P03AtanUp - q11EdgeS001G021082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6891191533888291081995581012182541849385932363147052740734084109758897925500643614186648736376411762226994291410279455167 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 390 : Nat) : Int)) * (((45045 * 2 ^ 390 : Nat) : Int) : Int) = (6891191533991601727152853783423051276614814869395234010671169332977657614770827555140054534555925747951839902961132493247 : Int) * ((45045 * 2 ^ 390 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanH0) + ((q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G021082P03AtanUp - q11EdgeS001G021082P03AtanDown)) = N3.frac (6891191533991601727152853783423051276614814869395234010671169332977657614770827555140054534555925747951839902961132493247) (((45045 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G021082P03AtanSeries.lo = N3.frac (6891191533888288404638300905997178215487690289500890640803764700447396931698221731687828962789521115857903706867944269377) (((45045 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b5a19bc1bf929d7e
  have hBridge52 : q11EdgeS001G021082P03AtanSeries.hi = N3.frac (6891191533991601727152853783423051276614814869395234010671169332977657614770827555140054534555925747951839902961132493247) (((45045 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_22604f893bd5ee83
  have hInt53 : (((45045 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6891191533888288404638300905997178215487690289500890640803764700447396931698221731687828962789521115857903706867944269377 : Int) * ((45045 * 2 ^ 390 : Nat) : Int) = (6891191533888288404638300905997178215487690289500890640803764700447396931698221731687828962789521115857903706867944269377 : Int) * ((45045 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanH0) - ((q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanP6) / (13 : Rat))) = q11EdgeS001G021082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6891191533991601727152853783423051276614814869395234010671169332977657614770827555140054534555925747951839902961132493247 : Int) * ((45045 * 2 ^ 390 : Nat) : Int) = (6891191533991601727152853783423051276614814869395234010671169332977657614770827555140054534555925747951839902961132493247 : Int) * ((45045 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanH0) + ((q11EdgeS001G021082P03AtanDown * q11EdgeS001G021082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G021082P03AtanUp - q11EdgeS001G021082P03AtanDown)) = q11EdgeS001G021082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_606ef94cc0c74e17 : q11EdgeS001G021082P03AtanShifted.lo = N3.frac (6891191533888288404638300905997178215487690289500890640803764700447396931698221731687828962789521115857903706867944269377) (((45045 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G021082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_91f4cc95eabcbc59 : q11EdgeS001G021082P03AtanShifted.hi = N3.frac (6891191533991601727152853783423051276614814869395234010671169332977657614770827555140054534555925747951839902961132493247) (((45045 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G021082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P03AtanShifted_exact : atanS q11EdgeS001G021082P03AtanReduced = q11EdgeS001G021082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G021082P03AtanReduced q11EdgeS001G021082P03AtanRatio q11EdgeS001G021082P03AtanIndex q11EdgeS001G021082P03AtanSeries q11EdgeS001G021082P03AtanShifted
    q11EdgeS001G021082P03AtanIndex_exact q11EdgeS001G021082P03AtanRatio_exact q11EdgeS001G021082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P03AtanSeries.lo = N3.frac (6891191533888288404638300905997178215487690289500890640803764700447396931698221731687828962789521115857903706867944269377) (((45045 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b5a19bc1bf929d7e
  have hBridge5 : q11EdgeS001G021082P03AtanSeries.hi = N3.frac (6891191533991601727152853783423051276614814869395234010671169332977657614770827555140054534555925747951839902961132493247) (((45045 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_22604f893bd5ee83
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 390 : Nat) : Int) + (6891191533888288404638300905997178215487690289500890640803764700447396931698221731687828962789521115857903706867944269377 : Int) * 1) * (((45045 * 2 ^ 390 : Nat) : Int) : Int) = (6891191533888288404638300905997178215487690289500890640803764700447396931698221731687828962789521115857903706867944269377 : Int) * 1 * ((45045 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G021082P03AtanSeries.lo) = N3.frac (6891191533888288404638300905997178215487690289500890640803764700447396931698221731687828962789521115857903706867944269377) (((45045 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 390 : Nat) : Int) + (6891191533991601727152853783423051276614814869395234010671169332977657614770827555140054534555925747951839902961132493247 : Int) * 1) * (((45045 * 2 ^ 390 : Nat) : Int) : Int) = (6891191533991601727152853783423051276614814869395234010671169332977657614770827555140054534555925747951839902961132493247 : Int) * 1 * ((45045 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G021082P03AtanSeries.hi) = N3.frac (6891191533991601727152853783423051276614814869395234010671169332977657614770827555140054534555925747951839902961132493247) (((45045 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G021082P03AtanShifted.lo = N3.frac (6891191533888288404638300905997178215487690289500890640803764700447396931698221731687828962789521115857903706867944269377) (((45045 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_606ef94cc0c74e17
  have hBridge17 : q11EdgeS001G021082P03AtanShifted.hi = N3.frac (6891191533991601727152853783423051276614814869395234010671169332977657614770827555140054534555925747951839902961132493247) (((45045 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_91f4cc95eabcbc59
  have hInt18 : (((45045 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (6891191533888288404638300905997178215487690289500890640803764700447396931698221731687828962789521115857903706867944269377 : Int) * ((45045 * 2 ^ 390 : Nat) : Int) = (6891191533888288404638300905997178215487690289500890640803764700447396931698221731687828962789521115857903706867944269377 : Int) * ((45045 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G021082P03AtanSeries.lo) = q11EdgeS001G021082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (6891191533991601727152853783423051276614814869395234010671169332977657614770827555140054534555925747951839902961132493247 : Int) * ((45045 * 2 ^ 390 : Nat) : Int) = (6891191533991601727152853783423051276614814869395234010671169332977657614770827555140054534555925747951839902961132493247 : Int) * ((45045 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G021082P03AtanSeries.hi) = q11EdgeS001G021082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G021082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9b1a8f998b55eecd : q11EdgeS001G021082P03AtanPositive.lo = N3.frac (3271818839175457126619615563002099104345758856723675639796270526227256000089410660739161253716601795923222665861891504125445110953799293) (((859165191650390625 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G021082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cd462abb30c800ed : q11EdgeS001G021082P03AtanPositive.hi = N3.frac (3271818839177427671874942962361672118457937651117479302605630000910454124355521647523111775255707669502841234198332569949626535256920451) (((859165191650390625 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G021082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P03AtanPositive_exact : atanP q11EdgeS001G021082P03AtanMagnitude = q11EdgeS001G021082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G021082P03AtanMagnitude q11EdgeS001G021082P03AtanReduced q11EdgeS001G021082P03AtanShifted q11EdgeS001G021082P03AtanPositive
    q11EdgeS001G021082P03AtanReduced_exact q11EdgeS001G021082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P03AtanMagnitude = N3.frac (1186448412004808693) (72066185500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (72066185500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72066185499999999 rfl
  have hInt7 : (1 : Int) * 72066185500000000 < (1186448412004808693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114382226504808692 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G021082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G021082P03AtanShifted.lo = N3.frac (6891191533888288404638300905997178215487690289500890640803764700447396931698221731687828962789521115857903706867944269377) (((45045 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_606ef94cc0c74e17
  have hBridge24 : q11EdgeS001G021082P03AtanShifted.hi = N3.frac (6891191533991601727152853783423051276614814869395234010671169332977657614770827555140054534555925747951839902961132493247) (((45045 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_91f4cc95eabcbc59
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 390 : Nat) : Int) - (6891191533991601727152853783423051276614814869395234010671169332977657614770827555140054534555925747951839902961132493247 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 390 : Nat) : Int) : Int) = (3271818839175457126619615563002099104345758856723675639796270526227256000089410660739161253716601795923222665861891504125445110953799293 : Int) * 100000000000000000000 * ((45045 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G021082P03AtanShifted.hi) = N3.frac (3271818839175457126619615563002099104345758856723675639796270526227256000089410660739161253716601795923222665861891504125445110953799293) (((859165191650390625 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 390 : Nat) : Int) - (6891191533888288404638300905997178215487690289500890640803764700447396931698221731687828962789521115857903706867944269377 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 390 : Nat) : Int) : Int) = (3271818839177427671874942962361672118457937651117479302605630000910454124355521647523111775255707669502841234198332569949626535256920451 : Int) * 200000000000000000000 * ((45045 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G021082P03AtanShifted.lo) = N3.frac (3271818839177427671874942962361672118457937651117479302605630000910454124355521647523111775255707669502841234198332569949626535256920451) (((859165191650390625 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G021082P03AtanPositive.lo = N3.frac (3271818839175457126619615563002099104345758856723675639796270526227256000089410660739161253716601795923222665861891504125445110953799293) (((859165191650390625 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9b1a8f998b55eecd
  have hBridge46 : q11EdgeS001G021082P03AtanPositive.hi = N3.frac (3271818839177427671874942962361672118457937651117479302605630000910454124355521647523111775255707669502841234198332569949626535256920451) (((859165191650390625 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cd462abb30c800ed
  have hInt47 : (((859165191650390625 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3271818839175457126619615563002099104345758856723675639796270526227256000089410660739161253716601795923222665861891504125445110953799293 : Int) * ((859165191650390625 * 2 ^ 390 : Nat) : Int) = (3271818839175457126619615563002099104345758856723675639796270526227256000089410660739161253716601795923222665861891504125445110953799293 : Int) * ((859165191650390625 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G021082P03AtanShifted.hi) = q11EdgeS001G021082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (3271818839177427671874942962361672118457937651117479302605630000910454124355521647523111775255707669502841234198332569949626535256920451 : Int) * ((859165191650390625 * 2 ^ 390 : Nat) : Int) = (3271818839177427671874942962361672118457937651117479302605630000910454124355521647523111775255707669502841234198332569949626535256920451 : Int) * ((859165191650390625 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G021082P03AtanShifted.lo) = q11EdgeS001G021082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G021082P03AtanValue_exact : atanI q11EdgeS001G021082P03AtanArgument = q11EdgeS001G021082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G021082P03AtanArgument q11EdgeS001G021082P03AtanMagnitude q11EdgeS001G021082P03AtanPositive q11EdgeS001G021082P03AtanValue
    q11EdgeS001G021082P03AtanMagnitude_exact q11EdgeS001G021082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P03AtanArgument = N3.frac (1186448412004808693) (72066185500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (72066185500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72066185499999999 rfl
  have hInt7 : (0 : Int) * 72066185500000000 ≤ (1186448412004808693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1186448412004808693 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G021082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G021082P03AtanPositive.lo = N3.frac (3271818839175457126619615563002099104345758856723675639796270526227256000089410660739161253716601795923222665861891504125445110953799293) (((859165191650390625 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9b1a8f998b55eecd
  have hBridge10 : q11EdgeS001G021082P03AtanPositive.hi = N3.frac (3271818839177427671874942962361672118457937651117479302605630000910454124355521647523111775255707669502841234198332569949626535256920451) (((859165191650390625 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cd462abb30c800ed
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 390) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1660405230208 : Int) * ((859165191650390625 * 2 ^ 390 : Nat) : Int) ≤ (3271818839175457126619615563002099104345758856723675639796270526227256000089410660739161253716601795923222665861891504125445110953799293 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1336106089265457819446353137814775921523360240835432201809987124451298705165375490523269079955384029756196826165000445352788578027962368 rfl
  have hInt13 : (3271818839175457126619615563002099104345758856723675639796270526227256000089410660739161253716601795923222665861891504125445110953799293 : Int) * 1099511627776 < ((1660405230208 : Int)+1) * ((859165191650390625 * 2 ^ 390 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 830475171863191248079415125504278135910498225275549298626696074272149216217793274114372061952930209794748678990481154647211421972037631 rfl
  have hBridge14 : (rdn q11EdgeS001G021082P03AtanPositive.lo) = N3.frac (1660405230208) 1099511627776 := root129_rdn_cert (1660405230208 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 390) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1660405230210 : Int)-1) * ((859165191650390625 * 2 ^ 390 : Nat) : Int) < (3271818839177427671874942962361672118457937651117479302605630000910454124355521647523111775255707669502841234198332569949626535256920451 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1336162249428111157577529549300047553969790238394319878224735455069467255681267895192075837175953799000260024047599703619659447954046975 rfl
  have hInt17 : (3271818839177427671874942962361672118457937651117479302605630000910454124355521647523111775255707669502841234198332569949626535256920451 : Int) * 1099511627776 ≤ (1660405230210 : Int) * ((859165191650390625 * 2 ^ 390 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 830419011700537909948238714019006503464068227716661622211947743653980665701900869445565304732360440550685481107881896380340552045953024 rfl
  have hBridge18 : (rup q11EdgeS001G021082P03AtanPositive.hi) = N3.frac (1660405230210) 1099511627776 := root129_rup_cert (1660405230210 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G021082P03AtanValue.lo = N3.frac (12971915861) (8589934592) := rfl
  have hBridge20 : q11EdgeS001G021082P03AtanValue.hi = N3.frac (830202615105) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1660405230208 : Int) * 8589934592 = (12971915861 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G021082P03AtanPositive.lo) = q11EdgeS001G021082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1660405230210 : Int) * 549755813888 = (830202615105 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G021082P03AtanPositive.hi) = q11EdgeS001G021082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G021082P03 : EV := ⟨⟨((-324324425473 : Rat) / 549755813888), ((-648648850941 : Rat) / 1099511627776)⟩, ⟨((316684057605 : Rat) / 549755813888), ((1266736230425 : Rat) / 2199023255552)⟩, ⟨((12971915861 : Rat) / 8589934592), ((830202615105 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G021082P03AtU_exact : edge q11EdgeS001G021082P03U q11EdgeS001G021082Y = q11EdgeS001G021082P03 := by
  refine q11Edge082_exact q11EdgeS001G021082P03U q11EdgeS001G021082Y q11EdgeS001G021082P03LogArgument q11EdgeS001G021082P03AtanArgument q11EdgeS001G021082P03LogValue q11EdgeS001G021082P03AtanValue q11EdgeS001G021082P03
    q11EdgeS001G021082P03LogArgument_exact q11EdgeS001G021082P03AtanArgument_exact q11EdgeS001G021082P03LogValue_exact q11EdgeS001G021082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P03U = N3.frac (3559345236014426079) (2004456609888511250) := rfl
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
  have hInt17 : 0 < (2004456609888511250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2004456609888511249 rfl
  have hInt18 : (0 : Int) * 2004456609888511250 ≤ (3559345236014426079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3559345236014426079 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G021082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1603565287910809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1603565287910808 rfl
  have hInt22 : (0 : Int) * 1603565287910809 ≤ (172958845200000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172958845200000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G021082P03LogValue.lo = N3.frac (316684057605) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G021082P03LogValue.hi = N3.frac (1266736230425) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (316684057605 : Int) * (549755813888 : Int) = (316684057605 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P03LogValue.lo) = N3.frac (316684057605) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1266736230425 : Int) * (2199023255552 : Int) = (1266736230425 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P03LogValue.hi) = N3.frac (1266736230425) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G021082P03AtanValue.lo = N3.frac (12971915861) (8589934592) := rfl
  have hBridge37 : q11EdgeS001G021082P03AtanValue.hi = N3.frac (830202615105) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((316684057605 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-233071756283 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P03LogValue.lo) - (1 : Rat)) = N3.frac (-233071756283) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2004456609888511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1101961674972439811184394240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3559345236014426079 : Int) * (-233071756283 : Int) * (1101961674972439811184394240000 : Int) = (-829582845375411429356807304357 : Int) * 2004456609888511250 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P03LogValue.lo) - (1 : Rat))) = N3.frac (-829582845375411429356807304357) (1101961674972439811184394240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (107613444821527325310976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (172958845200000 : Int) * (12971915861 : Int) * (107613444821527325310976 : Int) = (17528184276172841540625 : Int) * 1603565287910809 * 8589934592 := rfl
  have hBridge52 : (q11EdgeS001G021082Y * q11EdgeS001G021082P03AtanValue.lo) = N3.frac (17528184276172841540625) (107613444821527325310976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1101961674972439811184394240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (107613444821527325310976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1101961674972439811184394240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-829582845375411429356807304357 : Int) * 107613444821527325310976 + (17528184276172841540625 : Int) * 1101961674972439811184394240000) * (1101961674972439811184394240000 : Int) = (-650094238387401531980807304357 : Int) * 1101961674972439811184394240000 * 107613444821527325310976 := rfl
  have hBridge57 : ((q11EdgeS001G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P03AtanValue.lo)) = N3.frac (-650094238387401531980807304357) (1101961674972439811184394240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1266736230425 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-932287025127 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P03LogValue.hi) - (1 : Rat)) = N3.frac (-932287025127) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2004456609888511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (4407846699889759244737576960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3559345236014426079 : Int) * (-932287025127 : Int) * (4407846699889759244737576960000 : Int) = (-3318331381483848991247157087033 : Int) * 2004456609888511250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P03LogValue.hi) - (1 : Rat))) = N3.frac (-3318331381483848991247157087033) (4407846699889759244737576960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (6887260468577748819902464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (172958845200000 : Int) * (830202615105 : Int) * (6887260468577748819902464 : Int) = (1121803793676413099578125 : Int) * 1603565287910809 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G021082Y * q11EdgeS001G021082P03AtanValue.hi) = N3.frac (1121803793676413099578125) (6887260468577748819902464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4407846699889759244737576960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (6887260468577748819902464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (4407846699889759244737576960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3318331381483848991247157087033 : Int) * 6887260468577748819902464 + (1121803793676413099578125 : Int) * 4407846699889759244737576960000) * (4407846699889759244737576960000 : Int) = (-2600376953530944607517157087033 : Int) * 4407846699889759244737576960000 * 6887260468577748819902464 := rfl
  have hBridge77 : ((q11EdgeS001G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P03AtanValue.hi)) = N3.frac (-2600376953530944607517157087033) (4407846699889759244737576960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1101961674972439811184394240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-648648850946 : Int) * 1101961674972439811184394240000 ≤ (-650094238387401531980807304357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 271766023768962298905224019968 rfl
  have hInt80 : (-650094238387401531980807304357 : Int) * 1099511627776 < ((-648648850946 : Int)+1) * 1101961674972439811184394240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 830195651203477512279170220031 rfl
  have hBridge81 : (rdn ((q11EdgeS001G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P03AtanValue.lo))) = N3.frac (-648648850946) 1099511627776 := root129_rdn_cert (-648648850946 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4407846699889759244737576960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-648648850941 : Int)-1) * 4407846699889759244737576960000 < (-2600376953530944607517157087033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3974235973972220821745164091391 rfl
  have hInt84 : (-2600376953530944607517157087033 : Int) * 1099511627776 ≤ (-648648850941 : Int) * 4407846699889759244737576960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 433610725917538422992412868608 rfl
  have hBridge85 : (rup ((q11EdgeS001G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P03AtanValue.hi))) = N3.frac (-648648850941) 1099511627776 := root129_rup_cert (-648648850941 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G021082P03.g.lo = N3.frac (-324324425473) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-648648850946 : Int) * 549755813888 = (-324324425473 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P03AtanValue.lo))) = q11EdgeS001G021082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G021082P03.g.hi = N3.frac (-648648850941) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-648648850941 : Int) * 1099511627776 = (-648648850941 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P03AtanValue.hi))) = q11EdgeS001G021082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G021082P03.l.lo = N3.frac (316684057605) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (316684057605 : Int) * 549755813888 = (316684057605 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P03LogValue.lo) = q11EdgeS001G021082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G021082P03.l.hi = N3.frac (1266736230425) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1266736230425 : Int) * 2199023255552 = (1266736230425 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P03LogValue.hi) = q11EdgeS001G021082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G021082P03.a.lo = N3.frac (12971915861) (8589934592) := rfl
  have hInt107 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (12971915861 : Int) * 8589934592 = (12971915861 : Int) * 8589934592 := rfl
  have hBridge110 : q11EdgeS001G021082P03AtanValue.lo = q11EdgeS001G021082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G021082P03.a.hi = N3.frac (830202615105) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (830202615105 : Int) * 549755813888 = (830202615105 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G021082P03AtanValue.hi = q11EdgeS001G021082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G021082P03_exact : edge (q11EdgeS001G021082X - pinnedEdge 3) q11EdgeS001G021082Y = q11EdgeS001G021082P03 := by
  rw [q11EdgeS001G021082P03U_exact]
  exact q11EdgeS001G021082P03AtU_exact

end Li2Lean.P0.Q11Data
end
