/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G022.Coordinates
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
def q11EdgeS003G022082F03U : Rat := ((29877553464358299083229 : Rat) / 5103156446461967605000)
def q11EdgeS003G022082F03LogArgument : Rat := ((895373014620044620913584144743554741869066441 : Rat) / 26042205717066336838811277728069436025000000)
def q11EdgeS003G022082F03AtanArgument : Rat := ((29877553464358299083229 : Rat) / 1644631753450000000000)
theorem q11EdgeS003G022082F03U_exact : q11EdgeS003G022082X + frequencyEdge 3 = q11EdgeS003G022082F03U := by
  have hBridge1 : q11EdgeS003G022082X = N3.frac (12016505901741412465729) (5103156446461967605000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12016505901741412465729 : Int) * 2 + (7 : Int) * 5103156446461967605000) * (5103156446461967605000 : Int) = (29877553464358299083229 : Int) * 5103156446461967605000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G022082X + frequencyEdge 3) = N3.frac (29877553464358299083229) (5103156446461967605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G022082F03U = N3.frac (29877553464358299083229) (5103156446461967605000) := rfl
  have hInt9 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29877553464358299083229 : Int) * 5103156446461967605000 = (29877553464358299083229 : Int) * 5103156446461967605000 := rfl
  have hBridge12 : (q11EdgeS003G022082X + frequencyEdge 3) = q11EdgeS003G022082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G022082F03LogArgument_exact : q11EdgeS003G022082F03U ^ 2 + q11EdgeS003G022082Y ^ 2 = q11EdgeS003G022082F03LogArgument := by
  have hBridge1 : q11EdgeS003G022082F03U = N3.frac (29877553464358299083229) (5103156446461967605000) := rfl
  have hInt2 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29877553464358299083229 : Int) * (29877553464358299083229 : Int) * (26042205717066336838811277728069436025000000 : Int) = (892668201015588599326681644743554741869066441 : Int) * 5103156446461967605000 * 5103156446461967605000 := rfl
  have hBridge6 : (q11EdgeS003G022082F03U * q11EdgeS003G022082F03U) = N3.frac (892668201015588599326681644743554741869066441) (26042205717066336838811277728069436025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F03U ^ 2) = (q11EdgeS003G022082F03U * q11EdgeS003G022082F03U) := pow_two q11EdgeS003G022082F03U
  have hBridge8 : (q11EdgeS003G022082F03U ^ 2) = N3.frac (892668201015588599326681644743554741869066441) (26042205717066336838811277728069436025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082Y = N3.frac (328926350690000000) (1020631289292393521) := rfl
  have hInt10 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1041688228682653473552451109122777441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (328926350690000000 : Int) * (328926350690000000 : Int) * (1041688228682653473552451109122777441 : Int) = (108192544178240863476100000000000000 : Int) * 1020631289292393521 * 1020631289292393521 := rfl
  have hBridge14 : (q11EdgeS003G022082Y * q11EdgeS003G022082Y) = N3.frac (108192544178240863476100000000000000) (1041688228682653473552451109122777441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G022082Y ^ 2) = (q11EdgeS003G022082Y * q11EdgeS003G022082Y) := pow_two q11EdgeS003G022082Y
  have hBridge16 : (q11EdgeS003G022082Y ^ 2) = N3.frac (108192544178240863476100000000000000) (1041688228682653473552451109122777441) := hBridge15.trans hBridge14
  have hInt17 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1041688228682653473552451109122777441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((892668201015588599326681644743554741869066441 : Int) * 1041688228682653473552451109122777441 + (108192544178240863476100000000000000 : Int) * 26042205717066336838811277728069436025000000) * (26042205717066336838811277728069436025000000 : Int) = (895373014620044620913584144743554741869066441 : Int) * 26042205717066336838811277728069436025000000 * 1041688228682653473552451109122777441 := rfl
  have hBridge21 : ((q11EdgeS003G022082F03U ^ 2) + (q11EdgeS003G022082Y ^ 2)) = N3.frac (895373014620044620913584144743554741869066441) (26042205717066336838811277728069436025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G022082F03LogArgument = N3.frac (895373014620044620913584144743554741869066441) (26042205717066336838811277728069436025000000) := rfl
  have hInt23 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (895373014620044620913584144743554741869066441 : Int) * 26042205717066336838811277728069436025000000 = (895373014620044620913584144743554741869066441 : Int) * 26042205717066336838811277728069436025000000 := rfl
  have hBridge26 : ((q11EdgeS003G022082F03U ^ 2) + (q11EdgeS003G022082Y ^ 2)) = q11EdgeS003G022082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G022082F03AtanArgument_exact : q11EdgeS003G022082F03U / q11EdgeS003G022082Y = q11EdgeS003G022082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G022082F03U = N3.frac (29877553464358299083229) (5103156446461967605000) := rfl
  have hBridge2 : q11EdgeS003G022082Y = N3.frac (328926350690000000) (1020631289292393521) := rfl
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (328926350690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29877553464358299083229 : Int) * 1020631289292393521 * (1644631753450000000000 : Int) = (29877553464358299083229 : Int) * 5103156446461967605000 * (328926350690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G022082F03U / q11EdgeS003G022082Y) = N3.frac (29877553464358299083229) (1644631753450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G022082F03AtanArgument = N3.frac (29877553464358299083229) (1644631753450000000000) := rfl
  have hInt10 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29877553464358299083229 : Int) * 1644631753450000000000 = (29877553464358299083229 : Int) * 1644631753450000000000 := rfl
  have hBridge13 : (q11EdgeS003G022082F03U / q11EdgeS003G022082Y) = q11EdgeS003G022082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G022082F03LogK : Int := 5
def q11EdgeS003G022082F03LogDown : Rat := ((590671597835 : Rat) / 549755813888)
def q11EdgeS003G022082F03LogUp : Rat := ((1181343195671 : Rat) / 1099511627776)
def q11EdgeS003G022082F03LogY : Rat := ((40915783947 : Rat) / 1140427411723)
theorem q11EdgeS003G022082F03LogK_exact : logRed q11EdgeS003G022082F03LogArgument = q11EdgeS003G022082F03LogK := by
  have hBridge1 : q11EdgeS003G022082F03LogArgument = N3.frac (895373014620044620913584144743554741869066441) (26042205717066336838811277728069436025000000) := rfl
  have hInt2 : (26042205717066336838811277728069436025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10599019510559506252377003914078133627783161 : Int) * 895373014620044620913584144743554741869066441 + (-364411377219371539734911184008332068860946538 : Int) * 26042205717066336838811277728069436025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G022082F03LogArgument.num = (895373014620044620913584144743554741869066441 : Int) ∧ q11EdgeS003G022082F03LogArgument.den = (26042205717066336838811277728069436025000000 : Nat) := N3.canonical hInt2 (10599019510559506252377003914078133627783161) (-364411377219371539734911184008332068860946538) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 895373014620044620913584144743554741869066441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (895373014620044620913584144743554741869066441 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 895373014620044620913584144743554741869066441 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26042205717066336838811277728069436025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26042205717066336838811277728069436025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26042205717066336838811277728069436025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (833350582946122778841960887298221952800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (895373014620044620913584144743554741869066441 : Int) * 1 * (833350582946122778841960887298221952800000000 : Int) = (895373014620044620913584144743554741869066441 : Int) * 26042205717066336838811277728069436025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G022082F03LogArgument / pow2z (5 : Int)) = N3.frac (895373014620044620913584144743554741869066441) (833350582946122778841960887298221952800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (833350582946122778841960887298221952800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 833350582946122778841960887298221952799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (895373014620044620913584144743554741869066441 : Int) * 3 ≤ (4 : Int) * 833350582946122778841960887298221952800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 647283287924357252627091114962223585592800677 rfl
  have hBridge42 : (q11EdgeS003G022082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (833350582946122778841960887298221952800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 833350582946122778841960887298221952799999999 rfl
  have hInt45 : (2 : Int) * 833350582946122778841960887298221952800000000 ≤ (895373014620044620913584144743554741869066441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1019417877967888305056830659634220320007199323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G022082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G022082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G022082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 895373014620044620913584144743554741869066441 : Int) - (Nat.log2 26042205717066336838811277728069436025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G022082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G022082F03LogDown_exact : rdn (q11EdgeS003G022082F03LogArgument / pow2z q11EdgeS003G022082F03LogK) = q11EdgeS003G022082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G022082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G022082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G022082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F03LogArgument = N3.frac (895373014620044620913584144743554741869066441) (26042205717066336838811277728069436025000000) := rfl
  have hInt10 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (833350582946122778841960887298221952800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (895373014620044620913584144743554741869066441 : Int) * 1 * (833350582946122778841960887298221952800000000 : Int) = (895373014620044620913584144743554741869066441 : Int) * 26042205717066336838811277728069436025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F03LogArgument / pow2z q11EdgeS003G022082F03LogK) = N3.frac (895373014620044620913584144743554741869066441) (833350582946122778841960887298221952800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (833350582946122778841960887298221952800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1181343195670 : Int) * 833350582946122778841960887298221952800000000 ≤ (895373014620044620913584144743554741869066441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 559420305105018727300434287320838829405065216 rfl
  have hInt18 : (895373014620044620913584144743554741869066441 : Int) * 1099511627776 < ((1181343195670 : Int)+1) * 833350582946122778841960887298221952800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273930277841104051541526599977383123394934783 rfl
  have hBridge19 : (rdn (q11EdgeS003G022082F03LogArgument / pow2z q11EdgeS003G022082F03LogK)) = N3.frac (1181343195670) 1099511627776 := root129_rdn_cert (1181343195670 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G022082F03LogDown = N3.frac (590671597835) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1181343195670 : Int) * 549755813888 = (590671597835 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G022082F03LogArgument / pow2z q11EdgeS003G022082F03LogK)) = q11EdgeS003G022082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G022082F03LogUp_exact : rup (q11EdgeS003G022082F03LogArgument / pow2z q11EdgeS003G022082F03LogK) = q11EdgeS003G022082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G022082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G022082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G022082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F03LogArgument = N3.frac (895373014620044620913584144743554741869066441) (26042205717066336838811277728069436025000000) := rfl
  have hInt10 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (833350582946122778841960887298221952800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (895373014620044620913584144743554741869066441 : Int) * 1 * (833350582946122778841960887298221952800000000 : Int) = (895373014620044620913584144743554741869066441 : Int) * 26042205717066336838811277728069436025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F03LogArgument / pow2z q11EdgeS003G022082F03LogK) = N3.frac (895373014620044620913584144743554741869066441) (833350582946122778841960887298221952800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (833350582946122778841960887298221952800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1181343195671 : Int)-1) * 833350582946122778841960887298221952800000000 < (895373014620044620913584144743554741869066441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 559420305105018727300434287320838829405065215 rfl
  have hInt18 : (895373014620044620913584144743554741869066441 : Int) * 1099511627776 ≤ (1181343195671 : Int) * 833350582946122778841960887298221952800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 273930277841104051541526599977383123394934784 rfl
  have hBridge19 : (rup (q11EdgeS003G022082F03LogArgument / pow2z q11EdgeS003G022082F03LogK)) = N3.frac (1181343195671) 1099511627776 := root129_rup_cert (1181343195671 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G022082F03LogUp = N3.frac (1181343195671) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1181343195671 : Int) * 1099511627776 = (1181343195671 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G022082F03LogArgument / pow2z q11EdgeS003G022082F03LogK)) = q11EdgeS003G022082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G022082F03LogY_exact : logCoordinate q11EdgeS003G022082F03LogDown = q11EdgeS003G022082F03LogY := by
  have hBridge1 : q11EdgeS003G022082F03LogDown = N3.frac (590671597835) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((590671597835 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (40915783947 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G022082F03LogDown - (1 : Rat)) = N3.frac (40915783947) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((590671597835 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1140427411723 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G022082F03LogDown + (1 : Rat)) = N3.frac (1140427411723) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1140427411723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1140427411723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40915783947 : Int) * 549755813888 * (1140427411723 : Int) = (40915783947 : Int) * 549755813888 * (1140427411723 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G022082F03LogDown - (1 : Rat)) / (q11EdgeS003G022082F03LogDown + (1 : Rat))) = N3.frac (40915783947) (1140427411723) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G022082F03LogDown = ((q11EdgeS003G022082F03LogDown - (1 : Rat)) / (q11EdgeS003G022082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G022082F03LogDown = N3.frac (40915783947) (1140427411723) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G022082F03LogY = N3.frac (40915783947) (1140427411723) := rfl
  have hInt23 : (1140427411723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1140427411723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40915783947 : Int) * 1140427411723 = (40915783947 : Int) * 1140427411723 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G022082F03LogDown = q11EdgeS003G022082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G022082F03LogH0 : Rat := ((1433255612833478731354800659190120378088374791715862815611876600302066440404993549941881303883658038769506108916757384452908 : Rat) / 1432640438789838931937358003801351159525073866325901769704112193488051800539365867045649972909752419267149832493210747339865)
def q11EdgeS003G022082F03LogH1 : Rat := ((1102395683666209981209590154294033313001316206772048481059952705452527714492363971168883934202068481 : Rat) / 3304632465790091705537006501055113628081037992879193691013413798756322704927526118737467953095675555)
def q11EdgeS003G022082F03LogH2 : Rat := ((169549350486348885985325598338617166164642042263993733268816381906050372448 : Rat) / 846967245333270603982200492280441191552439867723887404418995742685257828265)
def q11EdgeS003G022082F03LogH3 : Rat := ((18625087098069535603384629864908090681416002466951 : Rat) / 130245076648047637779633063467931350694825527168957)
def q11EdgeS003G022082F03LogH4 : Rat := ((14321388407885408782205300 : Rat) / 128756893459512874825044171)
def q11EdgeS003G022082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G022082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G022082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G022082F03LogP1 : Rat := ((1674101375997582898809 : Rat) / 1300574681409220957828729)
def q11EdgeS003G022082F03LogP2 : Rat := ((2802615417117000431140437164746167533618481 : Rat) / 1691494501922696594540689135947160398634097755441)
def q11EdgeS003G022082F03LogP3 : Rat := ((4691862326187610169702170643214640694598056676371661237035289129 : Rat) / 2199914922943560010343377902027119978058285370711395855633755175805864489)
def q11EdgeS003G022082F03LogP4 : Rat := ((7854653176261898313233361280961804221395203104748234734267896247482054973337264747361 : Rat) / 2861153650034711433365373593987111366303928998163804061483475150438374636300888414491314245104481)
def q11EdgeS003G022082F03LogP5 : Rat := ((13149485690363829011008814562222441801867172094849448729102705604603598265638704919806161492870471412793049 : Rat) / 3721143996856724498538592217665847167597594457989355245984706996072861819582768485832857072492863426667921642839508434649)
def q11EdgeS003G022082F03LogP6 : Rat := ((22013572087898612450435359738419597680795906165530043302538028130500988204978759692654703760455309349491951779674830468625578641 : Rat) / 4839625668189769578004048274228225990288354222660900452794523939445823101708130676245809669738970583660724839530274047193308396154378724631231121)
theorem q11EdgeS003G022082F03LogH6_exact : hsum (q11EdgeS003G022082F03LogY ^ 2) 6 0 = q11EdgeS003G022082F03LogH6 := by
  have hBridge1 : q11EdgeS003G022082F03LogY = N3.frac (40915783947) (1140427411723) := rfl
  have hInt2 : (1140427411723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1140427411723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1300574681409220957828729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40915783947 : Int) * (40915783947 : Int) * (1300574681409220957828729 : Int) = (1674101375997582898809 : Int) * 1140427411723 * 1140427411723 := rfl
  have hBridge6 : (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogY) = N3.frac (1674101375997582898809) (1300574681409220957828729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F03LogY ^ 2) = (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogY) := pow_two q11EdgeS003G022082F03LogY
  have hBridge8 : (q11EdgeS003G022082F03LogY ^ 2) = N3.frac (1674101375997582898809) (1300574681409220957828729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G022082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G022082F03LogH5_exact : hsum (q11EdgeS003G022082F03LogY ^ 2) 5 1 = q11EdgeS003G022082F03LogH5 := by
  have hBridge1 : q11EdgeS003G022082F03LogY = N3.frac (40915783947) (1140427411723) := rfl
  have hInt2 : (1140427411723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1140427411723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1300574681409220957828729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40915783947 : Int) * (40915783947 : Int) * (1300574681409220957828729 : Int) = (1674101375997582898809 : Int) * 1140427411723 * 1140427411723 := rfl
  have hBridge6 : (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogY) = N3.frac (1674101375997582898809) (1300574681409220957828729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F03LogY ^ 2) = (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogY) := pow_two q11EdgeS003G022082F03LogY
  have hBridge8 : (q11EdgeS003G022082F03LogY ^ 2) = N3.frac (1674101375997582898809) (1300574681409220957828729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1300574681409220957828729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1674101375997582898809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1300574681409220957828729 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G022082F03LogY ^ 2) * q11EdgeS003G022082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G022082F03LogY ^ 2) * q11EdgeS003G022082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G022082F03LogY ^ 2) * q11EdgeS003G022082F03LogH6)) = q11EdgeS003G022082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082F03LogY ^ 2) 5 0 q11EdgeS003G022082F03LogH6 q11EdgeS003G022082F03LogH5 q11EdgeS003G022082F03LogH6_exact hBridge32
theorem q11EdgeS003G022082F03LogH4_exact : hsum (q11EdgeS003G022082F03LogY ^ 2) 4 2 = q11EdgeS003G022082F03LogH4 := by
  have hBridge1 : q11EdgeS003G022082F03LogY = N3.frac (40915783947) (1140427411723) := rfl
  have hInt2 : (1140427411723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1140427411723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1300574681409220957828729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40915783947 : Int) * (40915783947 : Int) * (1300574681409220957828729 : Int) = (1674101375997582898809 : Int) * 1140427411723 * 1140427411723 := rfl
  have hBridge6 : (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogY) = N3.frac (1674101375997582898809) (1300574681409220957828729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F03LogY ^ 2) = (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogY) := pow_two q11EdgeS003G022082F03LogY
  have hBridge8 : (q11EdgeS003G022082F03LogY ^ 2) = N3.frac (1674101375997582898809) (1300574681409220957828729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F03LogH4 = N3.frac (14321388407885408782205300) (128756893459512874825044171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1300574681409220957828729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14306321495501430536116019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1674101375997582898809 : Int) * (1 : Int) * (14306321495501430536116019 : Int) = (1674101375997582898809 : Int) * 1300574681409220957828729 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G022082F03LogY ^ 2) * q11EdgeS003G022082F03LogH5) = N3.frac (1674101375997582898809) (14306321495501430536116019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14306321495501430536116019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (128756893459512874825044171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14306321495501430536116019 + (1674101375997582898809 : Int) * 9) * (128756893459512874825044171 : Int) = (14321388407885408782205300 : Int) * 9 * 14306321495501430536116019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G022082F03LogY ^ 2) * q11EdgeS003G022082F03LogH5)) = N3.frac (14321388407885408782205300) (128756893459512874825044171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (128756893459512874825044171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (128756893459512874825044171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14321388407885408782205300 : Int) * 128756893459512874825044171 = (14321388407885408782205300 : Int) * 128756893459512874825044171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G022082F03LogY ^ 2) * q11EdgeS003G022082F03LogH5)) = q11EdgeS003G022082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082F03LogY ^ 2) 4 1 q11EdgeS003G022082F03LogH5 q11EdgeS003G022082F03LogH4 q11EdgeS003G022082F03LogH5_exact hBridge32
theorem q11EdgeS003G022082F03LogH3_exact : hsum (q11EdgeS003G022082F03LogY ^ 2) 3 3 = q11EdgeS003G022082F03LogH3 := by
  have hBridge1 : q11EdgeS003G022082F03LogY = N3.frac (40915783947) (1140427411723) := rfl
  have hInt2 : (1140427411723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1140427411723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1300574681409220957828729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40915783947 : Int) * (40915783947 : Int) * (1300574681409220957828729 : Int) = (1674101375997582898809 : Int) * 1140427411723 * 1140427411723 := rfl
  have hBridge6 : (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogY) = N3.frac (1674101375997582898809) (1300574681409220957828729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F03LogY ^ 2) = (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogY) := pow_two q11EdgeS003G022082F03LogY
  have hBridge8 : (q11EdgeS003G022082F03LogY ^ 2) = N3.frac (1674101375997582898809) (1300574681409220957828729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F03LogH3 = N3.frac (18625087098069535603384629864908090681416002466951) (130245076648047637779633063467931350694825527168957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082F03LogH4 = N3.frac (14321388407885408782205300) (128756893459512874825044171) := rfl
  have hInt19 : (1300574681409220957828729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (128756893459512874825044171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18606439521149662539947580495418764384975075309851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1674101375997582898809 : Int) * (14321388407885408782205300 : Int) * (18606439521149662539947580495418764384975075309851 : Int) = (2663939559981866205292767069903756634418165300 : Int) * 1300574681409220957828729 * 128756893459512874825044171 := rfl
  have hBridge23 : ((q11EdgeS003G022082F03LogY ^ 2) * q11EdgeS003G022082F03LogH4) = N3.frac (2663939559981866205292767069903756634418165300) (18606439521149662539947580495418764384975075309851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18606439521149662539947580495418764384975075309851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (130245076648047637779633063467931350694825527168957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18606439521149662539947580495418764384975075309851 + (2663939559981866205292767069903756634418165300 : Int) * 7) * (130245076648047637779633063467931350694825527168957 : Int) = (18625087098069535603384629864908090681416002466951 : Int) * 7 * 18606439521149662539947580495418764384975075309851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G022082F03LogY ^ 2) * q11EdgeS003G022082F03LogH4)) = N3.frac (18625087098069535603384629864908090681416002466951) (130245076648047637779633063467931350694825527168957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130245076648047637779633063467931350694825527168957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130245076648047637779633063467931350694825527168957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18625087098069535603384629864908090681416002466951 : Int) * 130245076648047637779633063467931350694825527168957 = (18625087098069535603384629864908090681416002466951 : Int) * 130245076648047637779633063467931350694825527168957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G022082F03LogY ^ 2) * q11EdgeS003G022082F03LogH4)) = q11EdgeS003G022082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082F03LogY ^ 2) 3 2 q11EdgeS003G022082F03LogH4 q11EdgeS003G022082F03LogH3 q11EdgeS003G022082F03LogH4_exact hBridge32
theorem q11EdgeS003G022082F03LogH2_exact : hsum (q11EdgeS003G022082F03LogY ^ 2) 2 4 = q11EdgeS003G022082F03LogH2 := by
  have hBridge1 : q11EdgeS003G022082F03LogY = N3.frac (40915783947) (1140427411723) := rfl
  have hInt2 : (1140427411723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1140427411723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1300574681409220957828729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40915783947 : Int) * (40915783947 : Int) * (1300574681409220957828729 : Int) = (1674101375997582898809 : Int) * 1140427411723 * 1140427411723 := rfl
  have hBridge6 : (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogY) = N3.frac (1674101375997582898809) (1300574681409220957828729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F03LogY ^ 2) = (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogY) := pow_two q11EdgeS003G022082F03LogY
  have hBridge8 : (q11EdgeS003G022082F03LogY ^ 2) = N3.frac (1674101375997582898809) (1300574681409220957828729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F03LogH2 = N3.frac (169549350486348885985325598338617166164642042263993733268816381906050372448) (846967245333270603982200492280441191552439867723887404418995742685257828265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082F03LogH3 = N3.frac (18625087098069535603384629864908090681416002466951) (130245076648047637779633063467931350694825527168957) := rfl
  have hInt19 : (1300574681409220957828729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130245076648047637779633063467931350694825527168957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (169393449066654120796440098456088238310487973544777480883799148537051565653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1674101375997582898809 : Int) * (18625087098069535603384629864908090681416002466951 : Int) * (169393449066654120796440098456088238310487973544777480883799148537051565653 : Int) = (31180283938953037777099976505785570830813743843250477003446673799761359 : Int) * 1300574681409220957828729 * 130245076648047637779633063467931350694825527168957 := rfl
  have hBridge23 : ((q11EdgeS003G022082F03LogY ^ 2) * q11EdgeS003G022082F03LogH3) = N3.frac (31180283938953037777099976505785570830813743843250477003446673799761359) (169393449066654120796440098456088238310487973544777480883799148537051565653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (169393449066654120796440098456088238310487973544777480883799148537051565653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (846967245333270603982200492280441191552439867723887404418995742685257828265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 169393449066654120796440098456088238310487973544777480883799148537051565653 + (31180283938953037777099976505785570830813743843250477003446673799761359 : Int) * 5) * (846967245333270603982200492280441191552439867723887404418995742685257828265 : Int) = (169549350486348885985325598338617166164642042263993733268816381906050372448 : Int) * 5 * 169393449066654120796440098456088238310487973544777480883799148537051565653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G022082F03LogY ^ 2) * q11EdgeS003G022082F03LogH3)) = N3.frac (169549350486348885985325598338617166164642042263993733268816381906050372448) (846967245333270603982200492280441191552439867723887404418995742685257828265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (846967245333270603982200492280441191552439867723887404418995742685257828265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (846967245333270603982200492280441191552439867723887404418995742685257828265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (169549350486348885985325598338617166164642042263993733268816381906050372448 : Int) * 846967245333270603982200492280441191552439867723887404418995742685257828265 = (169549350486348885985325598338617166164642042263993733268816381906050372448 : Int) * 846967245333270603982200492280441191552439867723887404418995742685257828265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G022082F03LogY ^ 2) * q11EdgeS003G022082F03LogH3)) = q11EdgeS003G022082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082F03LogY ^ 2) 2 3 q11EdgeS003G022082F03LogH3 q11EdgeS003G022082F03LogH2 q11EdgeS003G022082F03LogH3_exact hBridge32
theorem q11EdgeS003G022082F03LogH1_exact : hsum (q11EdgeS003G022082F03LogY ^ 2) 1 5 = q11EdgeS003G022082F03LogH1 := by
  have hBridge1 : q11EdgeS003G022082F03LogY = N3.frac (40915783947) (1140427411723) := rfl
  have hInt2 : (1140427411723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1140427411723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1300574681409220957828729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40915783947 : Int) * (40915783947 : Int) * (1300574681409220957828729 : Int) = (1674101375997582898809 : Int) * 1140427411723 * 1140427411723 := rfl
  have hBridge6 : (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogY) = N3.frac (1674101375997582898809) (1300574681409220957828729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F03LogY ^ 2) = (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogY) := pow_two q11EdgeS003G022082F03LogY
  have hBridge8 : (q11EdgeS003G022082F03LogY ^ 2) = N3.frac (1674101375997582898809) (1300574681409220957828729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F03LogH1 = N3.frac (1102395683666209981209590154294033313001316206772048481059952705452527714492363971168883934202068481) (3304632465790091705537006501055113628081037992879193691013413798756322704927526118737467953095675555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082F03LogH2 = N3.frac (169549350486348885985325598338617166164642042263993733268816381906050372448) (846967245333270603982200492280441191552439867723887404418995742685257828265) := rfl
  have hInt19 : (1300574681409220957828729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (846967245333270603982200492280441191552439867723887404418995742685257828265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1101544155263363901845668833685037876027012664293064563671137932918774234975842039579155984365225185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1674101375997582898809 : Int) * (169549350486348885985325598338617166164642042263993733268816381906050372448 : Int) * (1101544155263363901845668833685037876027012664293064563671137932918774234975842039579155984365225185 : Int) = (283842800948693121307106869665145658101180826327972462938257511251159838840643863242649945614432 : Int) * 1300574681409220957828729 * 846967245333270603982200492280441191552439867723887404418995742685257828265 := rfl
  have hBridge23 : ((q11EdgeS003G022082F03LogY ^ 2) * q11EdgeS003G022082F03LogH2) = N3.frac (283842800948693121307106869665145658101180826327972462938257511251159838840643863242649945614432) (1101544155263363901845668833685037876027012664293064563671137932918774234975842039579155984365225185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1101544155263363901845668833685037876027012664293064563671137932918774234975842039579155984365225185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3304632465790091705537006501055113628081037992879193691013413798756322704927526118737467953095675555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1101544155263363901845668833685037876027012664293064563671137932918774234975842039579155984365225185 + (283842800948693121307106869665145658101180826327972462938257511251159838840643863242649945614432 : Int) * 3) * (3304632465790091705537006501055113628081037992879193691013413798756322704927526118737467953095675555 : Int) = (1102395683666209981209590154294033313001316206772048481059952705452527714492363971168883934202068481 : Int) * 3 * 1101544155263363901845668833685037876027012664293064563671137932918774234975842039579155984365225185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G022082F03LogY ^ 2) * q11EdgeS003G022082F03LogH2)) = N3.frac (1102395683666209981209590154294033313001316206772048481059952705452527714492363971168883934202068481) (3304632465790091705537006501055113628081037992879193691013413798756322704927526118737467953095675555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3304632465790091705537006501055113628081037992879193691013413798756322704927526118737467953095675555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3304632465790091705537006501055113628081037992879193691013413798756322704927526118737467953095675555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1102395683666209981209590154294033313001316206772048481059952705452527714492363971168883934202068481 : Int) * 3304632465790091705537006501055113628081037992879193691013413798756322704927526118737467953095675555 = (1102395683666209981209590154294033313001316206772048481059952705452527714492363971168883934202068481 : Int) * 3304632465790091705537006501055113628081037992879193691013413798756322704927526118737467953095675555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G022082F03LogY ^ 2) * q11EdgeS003G022082F03LogH2)) = q11EdgeS003G022082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082F03LogY ^ 2) 1 4 q11EdgeS003G022082F03LogH2 q11EdgeS003G022082F03LogH1 q11EdgeS003G022082F03LogH2_exact hBridge32
theorem q11EdgeS003G022082F03LogH0_exact : hsum (q11EdgeS003G022082F03LogY ^ 2) 0 6 = q11EdgeS003G022082F03LogH0 := by
  have hBridge1 : q11EdgeS003G022082F03LogY = N3.frac (40915783947) (1140427411723) := rfl
  have hInt2 : (1140427411723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1140427411723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1300574681409220957828729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40915783947 : Int) * (40915783947 : Int) * (1300574681409220957828729 : Int) = (1674101375997582898809 : Int) * 1140427411723 * 1140427411723 := rfl
  have hBridge6 : (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogY) = N3.frac (1674101375997582898809) (1300574681409220957828729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F03LogY ^ 2) = (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogY) := pow_two q11EdgeS003G022082F03LogY
  have hBridge8 : (q11EdgeS003G022082F03LogY ^ 2) = N3.frac (1674101375997582898809) (1300574681409220957828729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F03LogH0 = N3.frac (1433255612833478731354800659190120378088374791715862815611876600302066440404993549941881303883658038769506108916757384452908) (1432640438789838931937358003801351159525073866325901769704112193488051800539365867045649972909752419267149832493210747339865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082F03LogH1 = N3.frac (1102395683666209981209590154294033313001316206772048481059952705452527714492363971168883934202068481) (3304632465790091705537006501055113628081037992879193691013413798756322704927526118737467953095675555) := rfl
  have hInt19 : (1300574681409220957828729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3304632465790091705537006501055113628081037992879193691013413798756322704927526118737467953095675555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1432640438789838931937358003801351159525073866325901769704112193488051800539365867045649972909752419267149832493210747339865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1674101375997582898809 : Int) * (1102395683666209981209590154294033313001316206772048481059952705452527714492363971168883934202068481 : Int) * (1432640438789838931937358003801351159525073866325901769704112193488051800539365867045649972909752419267149832493210747339865 : Int) = (615174043639799417442655388769218563300925389961045907764406814014639865627682896231330973905619502356276423546637113043 : Int) * 1300574681409220957828729 * 3304632465790091705537006501055113628081037992879193691013413798756322704927526118737467953095675555 := rfl
  have hBridge23 : ((q11EdgeS003G022082F03LogY ^ 2) * q11EdgeS003G022082F03LogH1) = N3.frac (615174043639799417442655388769218563300925389961045907764406814014639865627682896231330973905619502356276423546637113043) (1432640438789838931937358003801351159525073866325901769704112193488051800539365867045649972909752419267149832493210747339865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1432640438789838931937358003801351159525073866325901769704112193488051800539365867045649972909752419267149832493210747339865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1432640438789838931937358003801351159525073866325901769704112193488051800539365867045649972909752419267149832493210747339865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1432640438789838931937358003801351159525073866325901769704112193488051800539365867045649972909752419267149832493210747339865 + (615174043639799417442655388769218563300925389961045907764406814014639865627682896231330973905619502356276423546637113043 : Int) * 1) * (1432640438789838931937358003801351159525073866325901769704112193488051800539365867045649972909752419267149832493210747339865 : Int) = (1433255612833478731354800659190120378088374791715862815611876600302066440404993549941881303883658038769506108916757384452908 : Int) * 1 * 1432640438789838931937358003801351159525073866325901769704112193488051800539365867045649972909752419267149832493210747339865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G022082F03LogY ^ 2) * q11EdgeS003G022082F03LogH1)) = N3.frac (1433255612833478731354800659190120378088374791715862815611876600302066440404993549941881303883658038769506108916757384452908) (1432640438789838931937358003801351159525073866325901769704112193488051800539365867045649972909752419267149832493210747339865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1432640438789838931937358003801351159525073866325901769704112193488051800539365867045649972909752419267149832493210747339865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1432640438789838931937358003801351159525073866325901769704112193488051800539365867045649972909752419267149832493210747339865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1433255612833478731354800659190120378088374791715862815611876600302066440404993549941881303883658038769506108916757384452908 : Int) * 1432640438789838931937358003801351159525073866325901769704112193488051800539365867045649972909752419267149832493210747339865 = (1433255612833478731354800659190120378088374791715862815611876600302066440404993549941881303883658038769506108916757384452908 : Int) * 1432640438789838931937358003801351159525073866325901769704112193488051800539365867045649972909752419267149832493210747339865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G022082F03LogY ^ 2) * q11EdgeS003G022082F03LogH1)) = q11EdgeS003G022082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082F03LogY ^ 2) 0 5 q11EdgeS003G022082F03LogH1 q11EdgeS003G022082F03LogH0 q11EdgeS003G022082F03LogH1_exact hBridge32
theorem q11EdgeS003G022082F03LogP0_exact : (q11EdgeS003G022082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G022082F03LogP0 := by
  have hBridge1 : q11EdgeS003G022082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G022082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G022082F03LogP1_exact : (q11EdgeS003G022082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G022082F03LogP1 := by
  have hBridge1 : q11EdgeS003G022082F03LogP1 = N3.frac (1674101375997582898809) (1300574681409220957828729) := rfl
  have hBridge2 : q11EdgeS003G022082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G022082F03LogY = N3.frac (40915783947) (1140427411723) := rfl
  have hInt4 : (1140427411723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1140427411723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1300574681409220957828729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (40915783947 : Int) * (40915783947 : Int) * (1300574681409220957828729 : Int) = (1674101375997582898809 : Int) * 1140427411723 * 1140427411723 := rfl
  have hBridge8 : (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogY) = N3.frac (1674101375997582898809) (1300574681409220957828729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F03LogY ^ 2) = (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogY) := pow_two q11EdgeS003G022082F03LogY
  have hBridge10 : (q11EdgeS003G022082F03LogY ^ 2) = N3.frac (1674101375997582898809) (1300574681409220957828729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1300574681409220957828729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1300574681409220957828729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1674101375997582898809 : Int) * (1300574681409220957828729 : Int) = (1674101375997582898809 : Int) * 1 * 1300574681409220957828729 := rfl
  have hBridge15 : (q11EdgeS003G022082F03LogP0 * (q11EdgeS003G022082F03LogY ^ 2)) = N3.frac (1674101375997582898809) (1300574681409220957828729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1300574681409220957828729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1300574681409220957828729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1674101375997582898809 : Int) * 1300574681409220957828729 = (1674101375997582898809 : Int) * 1300574681409220957828729 := rfl
  have hBridge19 : (q11EdgeS003G022082F03LogP0 * (q11EdgeS003G022082F03LogY ^ 2)) = q11EdgeS003G022082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F03LogY ^ 2) 0 q11EdgeS003G022082F03LogP0 q11EdgeS003G022082F03LogP1 q11EdgeS003G022082F03LogP0_exact hBridge19
theorem q11EdgeS003G022082F03LogP2_exact : (q11EdgeS003G022082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G022082F03LogP2 := by
  have hBridge1 : q11EdgeS003G022082F03LogP2 = N3.frac (2802615417117000431140437164746167533618481) (1691494501922696594540689135947160398634097755441) := rfl
  have hBridge2 : q11EdgeS003G022082F03LogP1 = N3.frac (1674101375997582898809) (1300574681409220957828729) := rfl
  have hBridge3 : q11EdgeS003G022082F03LogY = N3.frac (40915783947) (1140427411723) := rfl
  have hInt4 : (1140427411723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1140427411723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1300574681409220957828729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (40915783947 : Int) * (40915783947 : Int) * (1300574681409220957828729 : Int) = (1674101375997582898809 : Int) * 1140427411723 * 1140427411723 := rfl
  have hBridge8 : (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogY) = N3.frac (1674101375997582898809) (1300574681409220957828729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F03LogY ^ 2) = (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogY) := pow_two q11EdgeS003G022082F03LogY
  have hBridge10 : (q11EdgeS003G022082F03LogY ^ 2) = N3.frac (1674101375997582898809) (1300574681409220957828729) := hBridge9.trans hBridge8
  have hInt11 : (1300574681409220957828729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1300574681409220957828729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1691494501922696594540689135947160398634097755441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1674101375997582898809 : Int) * (1674101375997582898809 : Int) * (1691494501922696594540689135947160398634097755441 : Int) = (2802615417117000431140437164746167533618481 : Int) * 1300574681409220957828729 * 1300574681409220957828729 := rfl
  have hBridge15 : (q11EdgeS003G022082F03LogP1 * (q11EdgeS003G022082F03LogY ^ 2)) = N3.frac (2802615417117000431140437164746167533618481) (1691494501922696594540689135947160398634097755441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1691494501922696594540689135947160398634097755441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1691494501922696594540689135947160398634097755441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2802615417117000431140437164746167533618481 : Int) * 1691494501922696594540689135947160398634097755441 = (2802615417117000431140437164746167533618481 : Int) * 1691494501922696594540689135947160398634097755441 := rfl
  have hBridge19 : (q11EdgeS003G022082F03LogP1 * (q11EdgeS003G022082F03LogY ^ 2)) = q11EdgeS003G022082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F03LogY ^ 2) 1 q11EdgeS003G022082F03LogP1 q11EdgeS003G022082F03LogP2 q11EdgeS003G022082F03LogP1_exact hBridge19
theorem q11EdgeS003G022082F03LogP3_exact : (q11EdgeS003G022082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G022082F03LogP3 := by
  have hBridge1 : q11EdgeS003G022082F03LogP3 = N3.frac (4691862326187610169702170643214640694598056676371661237035289129) (2199914922943560010343377902027119978058285370711395855633755175805864489) := rfl
  have hBridge2 : q11EdgeS003G022082F03LogP2 = N3.frac (2802615417117000431140437164746167533618481) (1691494501922696594540689135947160398634097755441) := rfl
  have hBridge3 : q11EdgeS003G022082F03LogY = N3.frac (40915783947) (1140427411723) := rfl
  have hInt4 : (1140427411723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1140427411723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1300574681409220957828729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (40915783947 : Int) * (40915783947 : Int) * (1300574681409220957828729 : Int) = (1674101375997582898809 : Int) * 1140427411723 * 1140427411723 := rfl
  have hBridge8 : (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogY) = N3.frac (1674101375997582898809) (1300574681409220957828729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F03LogY ^ 2) = (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogY) := pow_two q11EdgeS003G022082F03LogY
  have hBridge10 : (q11EdgeS003G022082F03LogY ^ 2) = N3.frac (1674101375997582898809) (1300574681409220957828729) := hBridge9.trans hBridge8
  have hInt11 : (1691494501922696594540689135947160398634097755441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1300574681409220957828729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2199914922943560010343377902027119978058285370711395855633755175805864489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2802615417117000431140437164746167533618481 : Int) * (1674101375997582898809 : Int) * (2199914922943560010343377902027119978058285370711395855633755175805864489 : Int) = (4691862326187610169702170643214640694598056676371661237035289129 : Int) * 1691494501922696594540689135947160398634097755441 * 1300574681409220957828729 := rfl
  have hBridge15 : (q11EdgeS003G022082F03LogP2 * (q11EdgeS003G022082F03LogY ^ 2)) = N3.frac (4691862326187610169702170643214640694598056676371661237035289129) (2199914922943560010343377902027119978058285370711395855633755175805864489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2199914922943560010343377902027119978058285370711395855633755175805864489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2199914922943560010343377902027119978058285370711395855633755175805864489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4691862326187610169702170643214640694598056676371661237035289129 : Int) * 2199914922943560010343377902027119978058285370711395855633755175805864489 = (4691862326187610169702170643214640694598056676371661237035289129 : Int) * 2199914922943560010343377902027119978058285370711395855633755175805864489 := rfl
  have hBridge19 : (q11EdgeS003G022082F03LogP2 * (q11EdgeS003G022082F03LogY ^ 2)) = q11EdgeS003G022082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F03LogY ^ 2) 2 q11EdgeS003G022082F03LogP2 q11EdgeS003G022082F03LogP3 q11EdgeS003G022082F03LogP2_exact hBridge19
theorem q11EdgeS003G022082F03LogP4_exact : (q11EdgeS003G022082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G022082F03LogP4 := by
  have hBridge1 : q11EdgeS003G022082F03LogP4 = N3.frac (7854653176261898313233361280961804221395203104748234734267896247482054973337264747361) (2861153650034711433365373593987111366303928998163804061483475150438374636300888414491314245104481) := rfl
  have hBridge2 : q11EdgeS003G022082F03LogP3 = N3.frac (4691862326187610169702170643214640694598056676371661237035289129) (2199914922943560010343377902027119978058285370711395855633755175805864489) := rfl
  have hBridge3 : q11EdgeS003G022082F03LogY = N3.frac (40915783947) (1140427411723) := rfl
  have hInt4 : (1140427411723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1140427411723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1300574681409220957828729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (40915783947 : Int) * (40915783947 : Int) * (1300574681409220957828729 : Int) = (1674101375997582898809 : Int) * 1140427411723 * 1140427411723 := rfl
  have hBridge8 : (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogY) = N3.frac (1674101375997582898809) (1300574681409220957828729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F03LogY ^ 2) = (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogY) := pow_two q11EdgeS003G022082F03LogY
  have hBridge10 : (q11EdgeS003G022082F03LogY ^ 2) = N3.frac (1674101375997582898809) (1300574681409220957828729) := hBridge9.trans hBridge8
  have hInt11 : (2199914922943560010343377902027119978058285370711395855633755175805864489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1300574681409220957828729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2861153650034711433365373593987111366303928998163804061483475150438374636300888414491314245104481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4691862326187610169702170643214640694598056676371661237035289129 : Int) * (1674101375997582898809 : Int) * (2861153650034711433365373593987111366303928998163804061483475150438374636300888414491314245104481 : Int) = (7854653176261898313233361280961804221395203104748234734267896247482054973337264747361 : Int) * 2199914922943560010343377902027119978058285370711395855633755175805864489 * 1300574681409220957828729 := rfl
  have hBridge15 : (q11EdgeS003G022082F03LogP3 * (q11EdgeS003G022082F03LogY ^ 2)) = N3.frac (7854653176261898313233361280961804221395203104748234734267896247482054973337264747361) (2861153650034711433365373593987111366303928998163804061483475150438374636300888414491314245104481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2861153650034711433365373593987111366303928998163804061483475150438374636300888414491314245104481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2861153650034711433365373593987111366303928998163804061483475150438374636300888414491314245104481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7854653176261898313233361280961804221395203104748234734267896247482054973337264747361 : Int) * 2861153650034711433365373593987111366303928998163804061483475150438374636300888414491314245104481 = (7854653176261898313233361280961804221395203104748234734267896247482054973337264747361 : Int) * 2861153650034711433365373593987111366303928998163804061483475150438374636300888414491314245104481 := rfl
  have hBridge19 : (q11EdgeS003G022082F03LogP3 * (q11EdgeS003G022082F03LogY ^ 2)) = q11EdgeS003G022082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F03LogY ^ 2) 3 q11EdgeS003G022082F03LogP3 q11EdgeS003G022082F03LogP4 q11EdgeS003G022082F03LogP3_exact hBridge19
theorem q11EdgeS003G022082F03LogP5_exact : (q11EdgeS003G022082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G022082F03LogP5 := by
  have hBridge1 : q11EdgeS003G022082F03LogP5 = N3.frac (13149485690363829011008814562222441801867172094849448729102705604603598265638704919806161492870471412793049) (3721143996856724498538592217665847167597594457989355245984706996072861819582768485832857072492863426667921642839508434649) := rfl
  have hBridge2 : q11EdgeS003G022082F03LogP4 = N3.frac (7854653176261898313233361280961804221395203104748234734267896247482054973337264747361) (2861153650034711433365373593987111366303928998163804061483475150438374636300888414491314245104481) := rfl
  have hBridge3 : q11EdgeS003G022082F03LogY = N3.frac (40915783947) (1140427411723) := rfl
  have hInt4 : (1140427411723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1140427411723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1300574681409220957828729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (40915783947 : Int) * (40915783947 : Int) * (1300574681409220957828729 : Int) = (1674101375997582898809 : Int) * 1140427411723 * 1140427411723 := rfl
  have hBridge8 : (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogY) = N3.frac (1674101375997582898809) (1300574681409220957828729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F03LogY ^ 2) = (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogY) := pow_two q11EdgeS003G022082F03LogY
  have hBridge10 : (q11EdgeS003G022082F03LogY ^ 2) = N3.frac (1674101375997582898809) (1300574681409220957828729) := hBridge9.trans hBridge8
  have hInt11 : (2861153650034711433365373593987111366303928998163804061483475150438374636300888414491314245104481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1300574681409220957828729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3721143996856724498538592217665847167597594457989355245984706996072861819582768485832857072492863426667921642839508434649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7854653176261898313233361280961804221395203104748234734267896247482054973337264747361 : Int) * (1674101375997582898809 : Int) * (3721143996856724498538592217665847167597594457989355245984706996072861819582768485832857072492863426667921642839508434649 : Int) = (13149485690363829011008814562222441801867172094849448729102705604603598265638704919806161492870471412793049 : Int) * 2861153650034711433365373593987111366303928998163804061483475150438374636300888414491314245104481 * 1300574681409220957828729 := rfl
  have hBridge15 : (q11EdgeS003G022082F03LogP4 * (q11EdgeS003G022082F03LogY ^ 2)) = N3.frac (13149485690363829011008814562222441801867172094849448729102705604603598265638704919806161492870471412793049) (3721143996856724498538592217665847167597594457989355245984706996072861819582768485832857072492863426667921642839508434649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3721143996856724498538592217665847167597594457989355245984706996072861819582768485832857072492863426667921642839508434649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3721143996856724498538592217665847167597594457989355245984706996072861819582768485832857072492863426667921642839508434649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13149485690363829011008814562222441801867172094849448729102705604603598265638704919806161492870471412793049 : Int) * 3721143996856724498538592217665847167597594457989355245984706996072861819582768485832857072492863426667921642839508434649 = (13149485690363829011008814562222441801867172094849448729102705604603598265638704919806161492870471412793049 : Int) * 3721143996856724498538592217665847167597594457989355245984706996072861819582768485832857072492863426667921642839508434649 := rfl
  have hBridge19 : (q11EdgeS003G022082F03LogP4 * (q11EdgeS003G022082F03LogY ^ 2)) = q11EdgeS003G022082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F03LogY ^ 2) 4 q11EdgeS003G022082F03LogP4 q11EdgeS003G022082F03LogP5 q11EdgeS003G022082F03LogP4_exact hBridge19
theorem q11EdgeS003G022082F03LogP6_exact : (q11EdgeS003G022082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G022082F03LogP6 := by
  have hBridge1 : q11EdgeS003G022082F03LogP6 = N3.frac (22013572087898612450435359738419597680795906165530043302538028130500988204978759692654703760455309349491951779674830468625578641) (4839625668189769578004048274228225990288354222660900452794523939445823101708130676245809669738970583660724839530274047193308396154378724631231121) := rfl
  have hBridge2 : q11EdgeS003G022082F03LogP5 = N3.frac (13149485690363829011008814562222441801867172094849448729102705604603598265638704919806161492870471412793049) (3721143996856724498538592217665847167597594457989355245984706996072861819582768485832857072492863426667921642839508434649) := rfl
  have hBridge3 : q11EdgeS003G022082F03LogY = N3.frac (40915783947) (1140427411723) := rfl
  have hInt4 : (1140427411723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1140427411723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1300574681409220957828729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (40915783947 : Int) * (40915783947 : Int) * (1300574681409220957828729 : Int) = (1674101375997582898809 : Int) * 1140427411723 * 1140427411723 := rfl
  have hBridge8 : (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogY) = N3.frac (1674101375997582898809) (1300574681409220957828729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F03LogY ^ 2) = (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogY) := pow_two q11EdgeS003G022082F03LogY
  have hBridge10 : (q11EdgeS003G022082F03LogY ^ 2) = N3.frac (1674101375997582898809) (1300574681409220957828729) := hBridge9.trans hBridge8
  have hInt11 : (3721143996856724498538592217665847167597594457989355245984706996072861819582768485832857072492863426667921642839508434649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1300574681409220957828729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4839625668189769578004048274228225990288354222660900452794523939445823101708130676245809669738970583660724839530274047193308396154378724631231121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13149485690363829011008814562222441801867172094849448729102705604603598265638704919806161492870471412793049 : Int) * (1674101375997582898809 : Int) * (4839625668189769578004048274228225990288354222660900452794523939445823101708130676245809669738970583660724839530274047193308396154378724631231121 : Int) = (22013572087898612450435359738419597680795906165530043302538028130500988204978759692654703760455309349491951779674830468625578641 : Int) * 3721143996856724498538592217665847167597594457989355245984706996072861819582768485832857072492863426667921642839508434649 * 1300574681409220957828729 := rfl
  have hBridge15 : (q11EdgeS003G022082F03LogP5 * (q11EdgeS003G022082F03LogY ^ 2)) = N3.frac (22013572087898612450435359738419597680795906165530043302538028130500988204978759692654703760455309349491951779674830468625578641) (4839625668189769578004048274228225990288354222660900452794523939445823101708130676245809669738970583660724839530274047193308396154378724631231121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4839625668189769578004048274228225990288354222660900452794523939445823101708130676245809669738970583660724839530274047193308396154378724631231121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4839625668189769578004048274228225990288354222660900452794523939445823101708130676245809669738970583660724839530274047193308396154378724631231121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22013572087898612450435359738419597680795906165530043302538028130500988204978759692654703760455309349491951779674830468625578641 : Int) * 4839625668189769578004048274228225990288354222660900452794523939445823101708130676245809669738970583660724839530274047193308396154378724631231121 = (22013572087898612450435359738419597680795906165530043302538028130500988204978759692654703760455309349491951779674830468625578641 : Int) * 4839625668189769578004048274228225990288354222660900452794523939445823101708130676245809669738970583660724839530274047193308396154378724631231121 := rfl
  have hBridge19 : (q11EdgeS003G022082F03LogP5 * (q11EdgeS003G022082F03LogY ^ 2)) = q11EdgeS003G022082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F03LogY ^ 2) 5 q11EdgeS003G022082F03LogP5 q11EdgeS003G022082F03LogP6 q11EdgeS003G022082F03LogP5_exact hBridge19
def q11EdgeS003G022082F03LogPositive : QI := ⟨((1944773225151 : Rat) / 549755813888), ((30387081643 : Rat) / 8589934592)⟩
theorem q11EdgeS003G022082F03LogPositive_exact : logPos q11EdgeS003G022082F03LogArgument q11EdgeS003G022082F03LogK = q11EdgeS003G022082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G022082F03LogArgument q11EdgeS003G022082F03LogK q11EdgeS003G022082F03LogDown q11EdgeS003G022082F03LogUp q11EdgeS003G022082F03LogY q11EdgeS003G022082F03LogH0 q11EdgeS003G022082F03LogP6 q11EdgeS003G022082F03LogPositive
    q11EdgeS003G022082F03LogDown_exact q11EdgeS003G022082F03LogUp_exact q11EdgeS003G022082F03LogY_exact q11EdgeS003G022082F03LogH0_exact q11EdgeS003G022082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082F03LogDown = N3.frac (590671597835) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G022082F03LogUp = N3.frac (1181343195671) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G022082F03LogY = N3.frac (40915783947) (1140427411723) := rfl
  have hBridge7 : q11EdgeS003G022082F03LogH0 = N3.frac (1433255612833478731354800659190120378088374791715862815611876600302066440404993549941881303883658038769506108916757384452908) (1432640438789838931937358003801351159525073866325901769704112193488051800539365867045649972909752419267149832493210747339865) := rfl
  have hBridge8 : q11EdgeS003G022082F03LogP6 = N3.frac (22013572087898612450435359738419597680795906165530043302538028130500988204978759692654703760455309349491951779674830468625578641) (4839625668189769578004048274228225990288354222660900452794523939445823101708130676245809669738970583660724839530274047193308396154378724631231121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (590671597835 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 590671597834 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G022082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1140427411723 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1140427411722 rfl
  have hInt15 : (0 : Int) * 1140427411723 ≤ (40915783947 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40915783947 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G022082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1140427411723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1432640438789838931937358003801351159525073866325901769704112193488051800539365867045649972909752419267149832493210747339865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1633822427538799023501379950246012897907404867294436642817605884369183090214858871126602339291694018569573199949465336558768749366237395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40915783947 : Int) * (1433255612833478731354800659190120378088374791715862815611876600302066440404993549941881303883658038769506108916757384452908 : Int) * (1633822427538799023501379950246012897907404867294436642817605884369183090214858871126602339291694018569573199949465336558768749366237395 : Int) = (58642776995519696260532678372676145386785895850207368376266641585184225413250067269350569836422404338322861684334695350092000523867876 : Int) * 1140427411723 * 1432640438789838931937358003801351159525073866325901769704112193488051800539365867045649972909752419267149832493210747339865 := rfl
  have hBridge21 : (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogH0) = N3.frac (58642776995519696260532678372676145386785895850207368376266641585184225413250067269350569836422404338322861684334695350092000523867876) (1633822427538799023501379950246012897907404867294436642817605884369183090214858871126602339291694018569573199949465336558768749366237395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1633822427538799023501379950246012897907404867294436642817605884369183090214858871126602339291694018569573199949465336558768749366237395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1633822427538799023501379950246012897907404867294436642817605884369183090214858871126602339291694018569573199949465336558768749366237395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (58642776995519696260532678372676145386785895850207368376266641585184225413250067269350569836422404338322861684334695350092000523867876 : Int) * (1633822427538799023501379950246012897907404867294436642817605884369183090214858871126602339291694018569573199949465336558768749366237395 : Int) = (117285553991039392521065356745352290773571791700414736752533283170368450826500134538701139672844808676645723368669390700184001047735752 : Int) * 1 * 1633822427538799023501379950246012897907404867294436642817605884369183090214858871126602339291694018569573199949465336558768749366237395 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogH0)) = N3.frac (117285553991039392521065356745352290773571791700414736752533283170368450826500134538701139672844808676645723368669390700184001047735752) (1633822427538799023501379950246012897907404867294436642817605884369183090214858871126602339291694018569573199949465336558768749366237395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1140427411723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4839625668189769578004048274228225990288354222660900452794523939445823101708130676245809669738970583660724839530274047193308396154378724631231121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5519241774481853334630922725794040691494466340578568337293017678610161622864323247295666400184899659750635063115604946741544646871662455664292654973037831483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40915783947 : Int) * (22013572087898612450435359738419597680795906165530043302538028130500988204978759692654703760455309349491951779674830468625578641 : Int) * (5519241774481853334630922725794040691494466340578568337293017678610161622864323247295666400184899659750635063115604946741544646871662455664292654973037831483 : Int) = (900702559450169320263097425146398693938107567670912470504200315738986754264906281308691981936077879692861813232517509368136937713013876027 : Int) * 1140427411723 * 4839625668189769578004048274228225990288354222660900452794523939445823101708130676245809669738970583660724839530274047193308396154378724631231121 := rfl
  have hBridge31 : (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogP6) = N3.frac (900702559450169320263097425146398693938107567670912470504200315738986754264906281308691981936077879692861813232517509368136937713013876027) (5519241774481853334630922725794040691494466340578568337293017678610161622864323247295666400184899659750635063115604946741544646871662455664292654973037831483) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1140427411723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1140427411723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1300574681409220957828729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (40915783947 : Int) * (40915783947 : Int) * (1300574681409220957828729 : Int) = (1674101375997582898809 : Int) * 1140427411723 * 1140427411723 := rfl
  have hBridge36 : (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogY) = N3.frac (1674101375997582898809) (1300574681409220957828729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G022082F03LogY ^ 2) = (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogY) := pow_two q11EdgeS003G022082F03LogY
  have hBridge38 : (q11EdgeS003G022082F03LogY ^ 2) = N3.frac (1674101375997582898809) (1300574681409220957828729) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1300574681409220957828729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1300574681409220957828729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1300574681409220957828729 - (1674101375997582898809 : Int) * 1) * (1300574681409220957828729 : Int) = (1298900580033223374929920 : Int) * 1 * 1300574681409220957828729 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G022082F03LogY ^ 2)) = N3.frac (1298900580033223374929920) (1300574681409220957828729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (5519241774481853334630922725794040691494466340578568337293017678610161622864323247295666400184899659750635063115604946741544646871662455664292654973037831483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1300574681409220957828729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5512137399484247062878986024572515374849186727980105530978281787835379498639529091422763033300250966774447513229736294900247560288870227780847021707849891840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1298900580033223374929920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (900702559450169320263097425146398693938107567670912470504200315738986754264906281308691981936077879692861813232517509368136937713013876027 : Int) * 1300574681409220957828729 * (5512137399484247062878986024572515374849186727980105530978281787835379498639529091422763033300250966774447513229736294900247560288870227780847021707849891840 : Int) = (900702559450169320263097425146398693938107567670912470504200315738986754264906281308691981936077879692861813232517509368136937713013876027 : Int) * 5519241774481853334630922725794040691494466340578568337293017678610161622864323247295666400184899659750635063115604946741544646871662455664292654973037831483 * (1298900580033223374929920 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogP6) / ((1 : Rat) - (q11EdgeS003G022082F03LogY ^ 2))) = N3.frac (900702559450169320263097425146398693938107567670912470504200315738986754264906281308691981936077879692861813232517509368136937713013876027) (5512137399484247062878986024572515374849186727980105530978281787835379498639529091422763033300250966774447513229736294900247560288870227780847021707849891840) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5512137399484247062878986024572515374849186727980105530978281787835379498639529091422763033300250966774447513229736294900247560288870227780847021707849891840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2756068699742123531439493012286257687424593363990052765489140893917689749319764545711381516650125483387223756614868147450123780144435113890423510853924945920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (900702559450169320263097425146398693938107567670912470504200315738986754264906281308691981936077879692861813232517509368136937713013876027 : Int) * (2756068699742123531439493012286257687424593363990052765489140893917689749319764545711381516650125483387223756614868147450123780144435113890423510853924945920 : Int) = (900702559450169320263097425146398693938107567670912470504200315738986754264906281308691981936077879692861813232517509368136937713013876027 : Int) * 1 * 5512137399484247062878986024572515374849186727980105530978281787835379498639529091422763033300250966774447513229736294900247560288870227780847021707849891840 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogP6) / ((1 : Rat) - (q11EdgeS003G022082F03LogY ^ 2)))) = N3.frac (900702559450169320263097425146398693938107567670912470504200315738986754264906281308691981936077879692861813232517509368136937713013876027) (2756068699742123531439493012286257687424593363990052765489140893917689749319764545711381516650125483387223756614868147450123780144435113890423510853924945920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G022082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G022082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G022082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G022082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1181343195671 : Int) * 549755813888 - (590671597835 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G022082F03LogUp - q11EdgeS003G022082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1181343195670 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (590671597835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1181343195670 : Int) = (1 : Int) * 1099511627776 * (590671597835 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G022082F03LogUp - q11EdgeS003G022082F03LogDown) / q11EdgeS003G022082F03LogDown) = N3.frac (1) (1181343195670) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1633822427538799023501379950246012897907404867294436642817605884369183090214858871126602339291694018569573199949465336558768749366237395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2756068699742123531439493012286257687424593363990052765489140893917689749319764545711381516650125483387223756614868147450123780144435113890423510853924945920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3858496179638972944015290217200760762394430709586073871684797251484765649047670363995934123310175676742113259260815406430173292202209159446592915195494924288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((117285553991039392521065356745352290773571791700414736752533283170368450826500134538701139672844808676645723368669390700184001047735752 : Int) * 2756068699742123531439493012286257687424593363990052765489140893917689749319764545711381516650125483387223756614868147450123780144435113890423510853924945920 - (900702559450169320263097425146398693938107567670912470504200315738986754264906281308691981936077879692861813232517509368136937713013876027 : Int) * 1633822427538799023501379950246012897907404867294436642817605884369183090214858871126602339291694018569573199949465336558768749366237395) * (3858496179638972944015290217200760762394430709586073871684797251484765649047670363995934123310175676742113259260815406430173292202209159446592915195494924288 : Int) = (276985952924507278161865745584767518738762527293356401206805138481788814580256488088682899740272520327631747226361360841411350914842669966565710831194534471 : Int) * 1633822427538799023501379950246012897907404867294436642817605884369183090214858871126602339291694018569573199949465336558768749366237395 * 2756068699742123531439493012286257687424593363990052765489140893917689749319764545711381516650125483387223756614868147450123780144435113890423510853924945920 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogP6) / ((1 : Rat) - (q11EdgeS003G022082F03LogY ^ 2))))) = N3.frac (276985952924507278161865745584767518738762527293356401206805138481788814580256488088682899740272520327631747226361360841411350914842669966565710831194534471) (3858496179638972944015290217200760762394430709586073871684797251484765649047670363995934123310175676742113259260815406430173292202209159446592915195494924288) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G022082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3858496179638972944015290217200760762394430709586073871684797251484765649047670363995934123310175676742113259260815406430173292202209159446592915195494924288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (367974870647332472230462094993663860549395628889663111847381329678036274819151913070290958720223968195163083959657230990426377506466785378131190795468800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((276985952924507278161865745584767518738762527293356401206805138481788814580256488088682899740272520327631747226361360841411350914842669966565710831194534471 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 3858496179638972944015290217200760762394430709586073871684797251484765649047670363995934123310175676742113259260815406430173292202209159446592915195494924288) * (367974870647332472230462094993663860549395628889663111847381329678036274819151913070290958720223968195163083959657230990426377506466785378131190795468800000000000000000000 : Int) = (1301719159461486724407733230848303517868821773634147488187838122133987826152735691074763518494128889518155428848507564118941487332110308714382621316551838280831410534332823 : Int) * 3858496179638972944015290217200760762394430709586073871684797251484765649047670363995934123310175676742113259260815406430173292202209159446592915195494924288 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogP6) / ((1 : Rat) - (q11EdgeS003G022082F03LogY ^ 2))))) + ((q11EdgeS003G022082F03LogK : Rat) * L2.lo)) = N3.frac (1301719159461486724407733230848303517868821773634147488187838122133987826152735691074763518494128889518155428848507564118941487332110308714382621316551838280831410534332823) (367974870647332472230462094993663860549395628889663111847381329678036274819151913070290958720223968195163083959657230990426377506466785378131190795468800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1633822427538799023501379950246012897907404867294436642817605884369183090214858871126602339291694018569573199949465336558768749366237395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2756068699742123531439493012286257687424593363990052765489140893917689749319764545711381516650125483387223756614868147450123780144435113890423510853924945920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (19292480898194864720076451086003803811972153547930369358423986257423828245238351819979670616550878383710566296304077032150866461011045797232964575977474621440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((117285553991039392521065356745352290773571791700414736752533283170368450826500134538701139672844808676645723368669390700184001047735752 : Int) * 2756068699742123531439493012286257687424593363990052765489140893917689749319764545711381516650125483387223756614868147450123780144435113890423510853924945920 + (900702559450169320263097425146398693938107567670912470504200315738986754264906281308691981936077879692861813232517509368136937713013876027 : Int) * 1633822427538799023501379950246012897907404867294436642817605884369183090214858871126602339291694018569573199949465336558768749366237395) * (19292480898194864720076451086003803811972153547930369358423986257423828245238351819979670616550878383710566296304077032150866461011045797232964575977474621440 : Int) = (1384929764622536403419164560226208077377176588516363721167531639801718659960086860789229058410050539959846483236897119907122139829458480986745682138166936733 : Int) * 1633822427538799023501379950246012897907404867294436642817605884369183090214858871126602339291694018569573199949465336558768749366237395 * 2756068699742123531439493012286257687424593363990052765489140893917689749319764545711381516650125483387223756614868147450123780144435113890423510853924945920 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogP6) / ((1 : Rat) - (q11EdgeS003G022082F03LogY ^ 2))))) = N3.frac (1384929764622536403419164560226208077377176588516363721167531639801718659960086860789229058410050539959846483236897119907122139829458480986745682138166936733) (19292480898194864720076451086003803811972153547930369358423986257423828245238351819979670616550878383710566296304077032150866461011045797232964575977474621440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (19292480898194864720076451086003803811972153547930369358423986257423828245238351819979670616550878383710566296304077032150866461011045797232964575977474621440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1181343195670 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3858496179638972944015290217200760762394430709586073871684797251484765649047670363995934123310175676742113259260815406430173292202209159446592915195494924288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1384929764622536403419164560226208077377176588516363721167531639801718659960086860789229058410050539959846483236897119907122139829458480986745682138166936733 : Int) * 1181343195670 + (1 : Int) * 19292480898194864720076451086003803811972153547930369358423986257423828245238351819979670616550878383710566296304077032150866461011045797232964575977474621440) * (3858496179638972944015290217200760762394430709586073871684797251484765649047670363995934123310175676742113259260815406430173292202209159446592915195494924288 : Int) = (276985952927773474787105858815652745562848487763331038105802275775276980255642820402306745018327424982970860162350249799937194789783731669898284512275008953 : Int) * 19292480898194864720076451086003803811972153547930369358423986257423828245238351819979670616550878383710566296304077032150866461011045797232964575977474621440 * 1181343195670 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogP6) / ((1 : Rat) - (q11EdgeS003G022082F03LogY ^ 2))))) + ((q11EdgeS003G022082F03LogUp - q11EdgeS003G022082F03LogDown) / q11EdgeS003G022082F03LogDown)) = N3.frac (276985952927773474787105858815652745562848487763331038105802275775276980255642820402306745018327424982970860162350249799937194789783731669898284512275008953) (3858496179638972944015290217200760762394430709586073871684797251484765649047670363995934123310175676742113259260815406430173292202209159446592915195494924288) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G022082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3858496179638972944015290217200760762394430709586073871684797251484765649047670363995934123310175676742113259260815406430173292202209159446592915195494924288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (367974870647332472230462094993663860549395628889663111847381329678036274819151913070290958720223968195163083959657230990426377506466785378131190795468800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((276985952927773474787105858815652745562848487763331038105802275775276980255642820402306745018327424982970860162350249799937194789783731669898284512275008953 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 3858496179638972944015290217200760762394430709586073871684797251484765649047670363995934123310175676742113259260815406430173292202209159446592915195494924288) * (367974870647332472230462094993663860549395628889663111847381329678036274819151913070290958720223968195163083959657230990426377506466785378131190795468800000000000000000000 : Int) = (1301719159461798213192955531771563261706575299516484909672877765501890442179977428304210661431149501898690438571459430969054060018424427932778182548364460377773641195341417 : Int) * 3858496179638972944015290217200760762394430709586073871684797251484765649047670363995934123310175676742113259260815406430173292202209159446592915195494924288 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogP6) / ((1 : Rat) - (q11EdgeS003G022082F03LogY ^ 2))))) + ((q11EdgeS003G022082F03LogUp - q11EdgeS003G022082F03LogDown) / q11EdgeS003G022082F03LogDown)) + ((q11EdgeS003G022082F03LogK : Rat) * L2.hi)) = N3.frac (1301719159461798213192955531771563261706575299516484909672877765501890442179977428304210661431149501898690438571459430969054060018424427932778182548364460377773641195341417) (367974870647332472230462094993663860549395628889663111847381329678036274819151913070290958720223968195163083959657230990426377506466785378131190795468800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (367974870647332472230462094993663860549395628889663111847381329678036274819151913070290958720223968195163083959657230990426377506466785378131190795468800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3889546450302 : Int) * 367974870647332472230462094993663860549395628889663111847381329678036274819151913070290958720223968195163083959657230990426377506466785378131190795468800000000000000000000 ≤ (1301719159461486724407733230848303517868821773634147488187838122133987826152735691074763518494128889518155428848507564118941487332110308714382621316551838280831410534332823 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36149665349244116618184278772026888488825528858373690533252250538452800462834429169187381337221096917923761206661634880585930365663849663741133650476015234396150875291648 rfl
  have hInt114 : (1301719159461486724407733230848303517868821773634147488187838122133987826152735691074763518494128889518155428848507564118941487332110308714382621316551838280831410534332823 : Int) * 1099511627776 < ((3889546450302 : Int)+1) * 367974870647332472230462094993663860549395628889663111847381329678036274819151913070290958720223968195163083959657230990426377506466785378131190795468800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 331825205298088355612277816221636972060570100031289421314129079139583474356317483901103577383002871277239322752995596109840447140802935714390057144992784765603849124708351 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogP6) / ((1 : Rat) - (q11EdgeS003G022082F03LogY ^ 2))))) + ((q11EdgeS003G022082F03LogK : Rat) * L2.lo))) = N3.frac (3889546450302) 1099511627776 := root129_rdn_cert (3889546450302 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (367974870647332472230462094993663860549395628889663111847381329678036274819151913070290958720223968195163083959657230990426377506466785378131190795468800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3889546450304 : Int)-1) * 367974870647332472230462094993663860549395628889663111847381329678036274819151913070290958720223968195163083959657230990426377506466785378131190795468800000000000000000000 < (1301719159461798213192955531771563261706575299516484909672877765501890442179977428304210661431149501898690438571459430969054060018424427932778182548364460377773641195341417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10660335975652586537150790879527513911594844663244090018999100021685386239171047334971392803384006961554585312293007062513812329025437328985739686705721556411793740398591 rfl
  have hInt118 : (1301719159461798213192955531771563261706575299516484909672877765501890442179977428304210661431149501898690438571459430969054060018424427932778182548364460377773641195341417 : Int) * 1099511627776 ≤ (3889546450304 : Int) * 367974870647332472230462094993663860549395628889663111847381329678036274819151913070290958720223968195163083959657230990426377506466785378131190795468800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 357314534671679885693311304114136346637800784226419021828382229656350888579980865735319565916839961233608498647364223927912565177441348049145451108763078443588206259601408 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogP6) / ((1 : Rat) - (q11EdgeS003G022082F03LogY ^ 2))))) + ((q11EdgeS003G022082F03LogUp - q11EdgeS003G022082F03LogDown) / q11EdgeS003G022082F03LogDown)) + ((q11EdgeS003G022082F03LogK : Rat) * L2.hi))) = N3.frac (3889546450304) 1099511627776 := root129_rup_cert (3889546450304 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G022082F03LogPositive.lo = N3.frac (1944773225151) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G022082F03LogPositive.hi = N3.frac (30387081643) (8589934592) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3889546450302 : Int) * 549755813888 = (1944773225151 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogP6) / ((1 : Rat) - (q11EdgeS003G022082F03LogY ^ 2))))) + ((q11EdgeS003G022082F03LogK : Rat) * L2.lo))) = q11EdgeS003G022082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3889546450304 : Int) * 8589934592 = (30387081643 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G022082F03LogY * q11EdgeS003G022082F03LogP6) / ((1 : Rat) - (q11EdgeS003G022082F03LogY ^ 2))))) + ((q11EdgeS003G022082F03LogUp - q11EdgeS003G022082F03LogDown) / q11EdgeS003G022082F03LogDown)) + ((q11EdgeS003G022082F03LogK : Rat) * L2.hi))) = q11EdgeS003G022082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G022082F03LogValue : QI := ⟨((1944773225151 : Rat) / 549755813888), ((30387081643 : Rat) / 8589934592)⟩
theorem q11EdgeS003G022082F03LogValue_exact : logI q11EdgeS003G022082F03LogArgument = q11EdgeS003G022082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G022082F03LogArgument q11EdgeS003G022082F03LogK q11EdgeS003G022082F03LogPositive q11EdgeS003G022082F03LogValue q11EdgeS003G022082F03LogK_exact q11EdgeS003G022082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082F03LogArgument = N3.frac (895373014620044620913584144743554741869066441) (26042205717066336838811277728069436025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26042205717066336838811277728069436025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26042205717066336838811277728069436024999999 rfl
  have hInt7 : (0 : Int) * 26042205717066336838811277728069436025000000 < (895373014620044620913584144743554741869066441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 895373014620044620913584144743554741869066440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G022082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G022082F03LogPositive.lo = N3.frac (1944773225151) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G022082F03LogPositive.hi = N3.frac (30387081643) (8589934592) := rfl
  have hBridge11 : q11EdgeS003G022082F03LogValue.lo = N3.frac (1944773225151) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G022082F03LogValue.hi = N3.frac (30387081643) (8589934592) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1944773225151 : Int) * 549755813888 = (1944773225151 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G022082F03LogPositive.lo = q11EdgeS003G022082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30387081643 : Int) * 8589934592 = (30387081643 : Int) * 8589934592 := rfl
  have hBridge20 : q11EdgeS003G022082F03LogPositive.hi = q11EdgeS003G022082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G022082F03AtanMagnitude : Rat := ((29877553464358299083229 : Rat) / 1644631753450000000000)
def q11EdgeS003G022082F03AtanReduced : Rat := ((1644631753450000000000 : Rat) / 29877553464358299083229)
def q11EdgeS003G022082F03AtanRatio : Rat := ((1644631753450000000000 : Rat) / 29877553464358299083229)
def q11EdgeS003G022082F03AtanDown : Rat := ((30261710325 : Rat) / 549755813888)
def q11EdgeS003G022082F03AtanUp : Rat := ((60523420651 : Rat) / 1099511627776)
def q11EdgeS003G022082F03AtanIndex : Nat := 0
theorem q11EdgeS003G022082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G022082F03AtanArgument = q11EdgeS003G022082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G022082F03AtanArgument = N3.frac (29877553464358299083229) (1644631753450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt5 : (0 : Int) * 1644631753450000000000 ≤ (29877553464358299083229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29877553464358299083229 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G022082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G022082F03AtanMagnitude = N3.frac (29877553464358299083229) (1644631753450000000000) := rfl
  have hInt8 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29877553464358299083229 : Int) * 1644631753450000000000 = (29877553464358299083229 : Int) * 1644631753450000000000 := rfl
  have hBridge11 : q11EdgeS003G022082F03AtanArgument = q11EdgeS003G022082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G022082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G022082F03AtanMagnitude = q11EdgeS003G022082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G022082F03AtanMagnitude = N3.frac (29877553464358299083229) (1644631753450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt5 : (1 : Int) * 1644631753450000000000 < (29877553464358299083229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28232921710908299083228 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G022082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29877553464358299083229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29877553464358299083229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1644631753450000000000 * (29877553464358299083229 : Int) = (1644631753450000000000 : Int) * 1 * (29877553464358299083229 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G022082F03AtanMagnitude) = N3.frac (1644631753450000000000) (29877553464358299083229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G022082F03AtanReduced = N3.frac (1644631753450000000000) (29877553464358299083229) := rfl
  have hInt14 : (29877553464358299083229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29877553464358299083229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1644631753450000000000 : Int) * 29877553464358299083229 = (1644631753450000000000 : Int) * 29877553464358299083229 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G022082F03AtanMagnitude) = q11EdgeS003G022082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G022082F03AtanIndex_exact : atIdx q11EdgeS003G022082F03AtanReduced = q11EdgeS003G022082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G022082F03AtanReduced = N3.frac (1644631753450000000000) (29877553464358299083229) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29877553464358299083229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29877553464358299083228 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1644631753450000000000 : Int) * 8 < (1 : Int) * 29877553464358299083229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16720499436758299083228 rfl
  have hBridge13 : q11EdgeS003G022082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G022082F03AtanIndex]
theorem q11EdgeS003G022082F03AtanRatio_exact : (q11EdgeS003G022082F03AtanReduced - (q11EdgeS003G022082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G022082F03AtanReduced * ((q11EdgeS003G022082F03AtanIndex : Rat) / 4)) = q11EdgeS003G022082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G022082F03AtanReduced = N3.frac (1644631753450000000000) (29877553464358299083229) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G022082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G022082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G022082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G022082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29877553464358299083229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29877553464358299083229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1644631753450000000000 : Int) * 1 - (0 : Int) * 29877553464358299083229) * (29877553464358299083229 : Int) = (1644631753450000000000 : Int) * 29877553464358299083229 * 1 := rfl
  have hBridge16 : (q11EdgeS003G022082F03AtanReduced - ((q11EdgeS003G022082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1644631753450000000000) (29877553464358299083229) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29877553464358299083229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1644631753450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29877553464358299083229 * 1 := rfl
  have hBridge22 : (q11EdgeS003G022082F03AtanReduced * ((q11EdgeS003G022082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G022082F03AtanReduced * ((q11EdgeS003G022082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29877553464358299083229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29877553464358299083229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1644631753450000000000 : Int) * 1 * (29877553464358299083229 : Int) = (1644631753450000000000 : Int) * 29877553464358299083229 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G022082F03AtanReduced - ((q11EdgeS003G022082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G022082F03AtanReduced * ((q11EdgeS003G022082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1644631753450000000000) (29877553464358299083229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G022082F03AtanRatio = N3.frac (1644631753450000000000) (29877553464358299083229) := rfl
  have hInt35 : (29877553464358299083229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29877553464358299083229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1644631753450000000000 : Int) * 29877553464358299083229 = (1644631753450000000000 : Int) * 29877553464358299083229 := rfl
  have hBridge38 : ((q11EdgeS003G022082F03AtanReduced - ((q11EdgeS003G022082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G022082F03AtanReduced * ((q11EdgeS003G022082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G022082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G022082F03AtanDown_exact : rdn q11EdgeS003G022082F03AtanRatio = q11EdgeS003G022082F03AtanDown := by
  have hBridge1 : q11EdgeS003G022082F03AtanRatio = N3.frac (1644631753450000000000) (29877553464358299083229) := rfl
  have hInt2 : 0 < (29877553464358299083229 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (60523420650 : Int) * 29877553464358299083229 ≤ (1644631753450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11684486094421872721150 rfl
  have hInt4 : (1644631753450000000000 : Int) * 1099511627776 < ((60523420650 : Int)+1) * 29877553464358299083229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18193067369936426362078 rfl
  have hBridge5 : (rdn q11EdgeS003G022082F03AtanRatio) = N3.frac (60523420650) 1099511627776 := root129_rdn_cert (60523420650 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G022082F03AtanDown = N3.frac (30261710325) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60523420650 : Int) * 549755813888 = (30261710325 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G022082F03AtanRatio) = q11EdgeS003G022082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G022082F03AtanUp_exact : rup q11EdgeS003G022082F03AtanRatio = q11EdgeS003G022082F03AtanUp := by
  have hBridge1 : q11EdgeS003G022082F03AtanRatio = N3.frac (1644631753450000000000) (29877553464358299083229) := rfl
  have hInt2 : 0 < (29877553464358299083229 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((60523420651 : Int)-1) * 29877553464358299083229 < (1644631753450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11684486094421872721149 rfl
  have hInt4 : (1644631753450000000000 : Int) * 1099511627776 ≤ (60523420651 : Int) * 29877553464358299083229 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18193067369936426362079 rfl
  have hBridge5 : (rup q11EdgeS003G022082F03AtanRatio) = N3.frac (60523420651) 1099511627776 := root129_rup_cert (60523420651 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G022082F03AtanUp = N3.frac (60523420651) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60523420651 : Int) * 1099511627776 = (60523420651 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G022082F03AtanRatio) = q11EdgeS003G022082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G022082F03AtanH0 : Rat := ((2519186044071299392311676521710469454936940564598596755625874247918307933755175875625781483322357077108756114786459349 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G022082F03AtanH1 : Rat := ((8328563104484293288418145880971668812531755995564387614659835229008362261504162633422265531721 : Rat) / (3 * 2 ^ 312))
def q11EdgeS003G022082F03AtanH2 : Rat := ((27547375806796358592209127727825738990726603078133466213087721053362809 : Rat) / (5 * 2 ^ 234))
def q11EdgeS003G022082F03AtanH3 : Rat := ((91129116694618442110512376809385722402143657061 : Rat) / (7 * 2 ^ 156))
def q11EdgeS003G022082F03AtanH4 : Rat := ((301482187630371120544669 : Rat) / (9 * 2 ^ 78))
def q11EdgeS003G022082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G022082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G022082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G022082F03AtanP1 : Rat := ((915771111794211605625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G022082F03AtanP2 : Rat := ((838636729196806410535372273259440531640625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G022082F03AtanP3 : Rat := ((767999289888020567459393907414984375901452325807879396728515625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G022082F03AtanP4 : Rat := ((703311563557917609793964247315000242164311957287596696145349040239220141754150390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G022082F03AtanP5 : Rat := ((644072412497159528515446102413863109025971943152428997619724300005697244612219554964144120121002197265625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G022082F03AtanP6 : Rat := ((589822909268503850640962642762183622765890862314000352296123136048285211505525071316549099290423477568586592733860015869140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G022082F03AtanH6_exact : hsum (-q11EdgeS003G022082F03AtanDown ^ 2) 6 0 = q11EdgeS003G022082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G022082F03AtanDown = N3.frac (30261710325) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30261710325 : Int) * (30261710325 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (915771111794211605625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanDown) = N3.frac (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F03AtanDown ^ 2) = (q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanDown) := pow_two q11EdgeS003G022082F03AtanDown
  have hBridge8 : (q11EdgeS003G022082F03AtanDown ^ 2) = N3.frac (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082F03AtanDown ^ 2)) = N3.frac (-915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G022082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G022082F03AtanH5_exact : hsum (-q11EdgeS003G022082F03AtanDown ^ 2) 5 1 = q11EdgeS003G022082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G022082F03AtanDown = N3.frac (30261710325) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30261710325 : Int) * (30261710325 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (915771111794211605625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanDown) = N3.frac (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F03AtanDown ^ 2) = (q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanDown) := pow_two q11EdgeS003G022082F03AtanDown
  have hBridge8 : (q11EdgeS003G022082F03AtanDown ^ 2) = N3.frac (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082F03AtanDown ^ 2)) = N3.frac (-915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-915771111794211605625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G022082F03AtanDown ^ 2)) * q11EdgeS003G022082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G022082F03AtanDown ^ 2)) * q11EdgeS003G022082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G022082F03AtanDown ^ 2)) * q11EdgeS003G022082F03AtanH6)) = q11EdgeS003G022082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082F03AtanDown ^ 2) 5 0 q11EdgeS003G022082F03AtanH6 q11EdgeS003G022082F03AtanH5 q11EdgeS003G022082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f4233ecde510c954 : q11EdgeS003G022082F03AtanH4 = N3.frac (301482187630371120544669) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G022082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F03AtanH4_exact : hsum (-q11EdgeS003G022082F03AtanDown ^ 2) 4 2 = q11EdgeS003G022082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G022082F03AtanDown = N3.frac (30261710325) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30261710325 : Int) * (30261710325 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (915771111794211605625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanDown) = N3.frac (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F03AtanDown ^ 2) = (q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanDown) := pow_two q11EdgeS003G022082F03AtanDown
  have hBridge8 : (q11EdgeS003G022082F03AtanDown ^ 2) = N3.frac (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082F03AtanDown ^ 2)) = N3.frac (-915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082F03AtanH4 = N3.frac (301482187630371120544669) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f4233ecde510c954
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-915771111794211605625 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-83251919254019236875 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G022082F03AtanDown ^ 2)) * q11EdgeS003G022082F03AtanH5) = N3.frac (-83251919254019236875) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-83251919254019236875 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301482187630371120544669 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G022082F03AtanDown ^ 2)) * q11EdgeS003G022082F03AtanH5)) = N3.frac (301482187630371120544669) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301482187630371120544669 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301482187630371120544669 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G022082F03AtanDown ^ 2)) * q11EdgeS003G022082F03AtanH5)) = q11EdgeS003G022082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082F03AtanDown ^ 2) 4 1 q11EdgeS003G022082F03AtanH5 q11EdgeS003G022082F03AtanH4 q11EdgeS003G022082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6ddc9925f26ed963 : q11EdgeS003G022082F03AtanH3 = N3.frac (91129116694618442110512376809385722402143657061) (((7 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G022082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F03AtanH3_exact : hsum (-q11EdgeS003G022082F03AtanDown ^ 2) 3 3 = q11EdgeS003G022082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G022082F03AtanDown = N3.frac (30261710325) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30261710325 : Int) * (30261710325 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (915771111794211605625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanDown) = N3.frac (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F03AtanDown ^ 2) = (q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanDown) := pow_two q11EdgeS003G022082F03AtanDown
  have hBridge8 : (q11EdgeS003G022082F03AtanDown ^ 2) = N3.frac (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082F03AtanDown ^ 2)) = N3.frac (-915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082F03AtanH3 = N3.frac (91129116694618442110512376809385722402143657061) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6ddc9925f26ed963
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082F03AtanH4 = N3.frac (301482187630371120544669) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f4233ecde510c954
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-915771111794211605625 : Int) * (301482187630371120544669 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (-30676519794712896745417890768852332336018125 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082F03AtanDown ^ 2)) * q11EdgeS003G022082F03AtanH4) = N3.frac (-30676519794712896745417890768852332336018125) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 156 : Nat) : Int) + (-30676519794712896745417890768852332336018125 : Int) * 7) * (((7 * 2 ^ 156 : Nat) : Int) : Int) = (91129116694618442110512376809385722402143657061 : Int) * 7 * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G022082F03AtanDown ^ 2)) * q11EdgeS003G022082F03AtanH4)) = N3.frac (91129116694618442110512376809385722402143657061) (((7 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (91129116694618442110512376809385722402143657061 : Int) * ((7 * 2 ^ 156 : Nat) : Int) = (91129116694618442110512376809385722402143657061 : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G022082F03AtanDown ^ 2)) * q11EdgeS003G022082F03AtanH4)) = q11EdgeS003G022082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082F03AtanDown ^ 2) 3 2 q11EdgeS003G022082F03AtanH4 q11EdgeS003G022082F03AtanH3 q11EdgeS003G022082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5b36a6f621e6c748 : q11EdgeS003G022082F03AtanH2 = N3.frac (27547375806796358592209127727825738990726603078133466213087721053362809) (((5 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G022082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F03AtanH2_exact : hsum (-q11EdgeS003G022082F03AtanDown ^ 2) 2 4 = q11EdgeS003G022082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G022082F03AtanDown = N3.frac (30261710325) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30261710325 : Int) * (30261710325 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (915771111794211605625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanDown) = N3.frac (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F03AtanDown ^ 2) = (q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanDown) := pow_two q11EdgeS003G022082F03AtanDown
  have hBridge8 : (q11EdgeS003G022082F03AtanDown ^ 2) = N3.frac (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082F03AtanDown ^ 2)) = N3.frac (-915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082F03AtanH2 = N3.frac (27547375806796358592209127727825738990726603078133466213087721053362809) (((5 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5b36a6f621e6c748
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082F03AtanH3 = N3.frac (91129116694618442110512376809385722402143657061) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6ddc9925f26ed963
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-915771111794211605625 : Int) * (91129116694618442110512376809385722402143657061 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (-11921916073179311505979144256472563815566562109616001512475168366875 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082F03AtanDown ^ 2)) * q11EdgeS003G022082F03AtanH3) = N3.frac (-11921916073179311505979144256472563815566562109616001512475168366875) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((5 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 234 : Nat) : Int) + (-11921916073179311505979144256472563815566562109616001512475168366875 : Int) * 5) * (((5 * 2 ^ 234 : Nat) : Int) : Int) = (27547375806796358592209127727825738990726603078133466213087721053362809 : Int) * 5 * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G022082F03AtanDown ^ 2)) * q11EdgeS003G022082F03AtanH3)) = N3.frac (27547375806796358592209127727825738990726603078133466213087721053362809) (((5 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((5 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt31 : (((5 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt32 : (27547375806796358592209127727825738990726603078133466213087721053362809 : Int) * ((5 * 2 ^ 234 : Nat) : Int) = (27547375806796358592209127727825738990726603078133466213087721053362809 : Int) * ((5 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G022082F03AtanDown ^ 2)) * q11EdgeS003G022082F03AtanH3)) = q11EdgeS003G022082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082F03AtanDown ^ 2) 2 3 q11EdgeS003G022082F03AtanH3 q11EdgeS003G022082F03AtanH2 q11EdgeS003G022082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3a507c95ff592ffb : q11EdgeS003G022082F03AtanH1 = N3.frac (8328563104484293288418145880971668812531755995564387614659835229008362261504162633422265531721) (((3 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G022082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F03AtanH1_exact : hsum (-q11EdgeS003G022082F03AtanDown ^ 2) 1 5 = q11EdgeS003G022082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G022082F03AtanDown = N3.frac (30261710325) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30261710325 : Int) * (30261710325 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (915771111794211605625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanDown) = N3.frac (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F03AtanDown ^ 2) = (q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanDown) := pow_two q11EdgeS003G022082F03AtanDown
  have hBridge8 : (q11EdgeS003G022082F03AtanDown ^ 2) = N3.frac (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082F03AtanDown ^ 2)) = N3.frac (-915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082F03AtanH1 = N3.frac (8328563104484293288418145880971668812531755995564387614659835229008362261504162633422265531721) (((3 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3a507c95ff592ffb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082F03AtanH2 = N3.frac (27547375806796358592209127727825738990726603078133466213087721053362809) (((5 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5b36a6f621e6c748
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((5 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt22 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-915771111794211605625 : Int) * (27547375806796358592209127727825738990726603078133466213087721053362809 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (-5045418193920573645802552917714711711686181630429089315265350515727847442154838368310040125 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((5 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082F03AtanDown ^ 2)) * q11EdgeS003G022082F03AtanH2) = N3.frac (-5045418193920573645802552917714711711686181630429089315265350515727847442154838368310040125) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((3 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 2)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 312 : Nat) : Int) + (-5045418193920573645802552917714711711686181630429089315265350515727847442154838368310040125 : Int) * 3) * (((3 * 2 ^ 312 : Nat) : Int) : Int) = (8328563104484293288418145880971668812531755995564387614659835229008362261504162633422265531721 : Int) * 3 * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G022082F03AtanDown ^ 2)) * q11EdgeS003G022082F03AtanH2)) = N3.frac (8328563104484293288418145880971668812531755995564387614659835229008362261504162633422265531721) (((3 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 2)
  have hInt31 : (((3 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 2)
  have hInt32 : (8328563104484293288418145880971668812531755995564387614659835229008362261504162633422265531721 : Int) * ((3 * 2 ^ 312 : Nat) : Int) = (8328563104484293288418145880971668812531755995564387614659835229008362261504162633422265531721 : Int) * ((3 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G022082F03AtanDown ^ 2)) * q11EdgeS003G022082F03AtanH2)) = q11EdgeS003G022082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082F03AtanDown ^ 2) 1 4 q11EdgeS003G022082F03AtanH2 q11EdgeS003G022082F03AtanH1 q11EdgeS003G022082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_edb0c5bece19bd15 : q11EdgeS003G022082F03AtanH0 = N3.frac (2519186044071299392311676521710469454936940564598596755625874247918307933755175875625781483322357077108756114786459349) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G022082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F03AtanH0_exact : hsum (-q11EdgeS003G022082F03AtanDown ^ 2) 0 6 = q11EdgeS003G022082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G022082F03AtanDown = N3.frac (30261710325) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30261710325 : Int) * (30261710325 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (915771111794211605625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanDown) = N3.frac (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F03AtanDown ^ 2) = (q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanDown) := pow_two q11EdgeS003G022082F03AtanDown
  have hBridge8 : (q11EdgeS003G022082F03AtanDown ^ 2) = N3.frac (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082F03AtanDown ^ 2)) = N3.frac (-915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082F03AtanH0 = N3.frac (2519186044071299392311676521710469454936940564598596755625874247918307933755175875625781483322357077108756114786459349) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_edb0c5bece19bd15
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082F03AtanH1 = N3.frac (8328563104484293288418145880971668812531755995564387614659835229008362261504162633422265531721) (((3 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3a507c95ff592ffb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 2)
  have hInt22 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-915771111794211605625 : Int) * (8328563104484293288418145880971668812531755995564387614659835229008362261504162633422265531721 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (-2542352497947277274182044698721828588162748711191831122816529953418259620645603504731556990277523902868076593176875 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082F03AtanDown ^ 2)) * q11EdgeS003G022082F03AtanH1) = N3.frac (-2542352497947277274182044698721828588162748711191831122816529953418259620645603504731556990277523902868076593176875) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 390 : Nat) : Int) + (-2542352497947277274182044698721828588162748711191831122816529953418259620645603504731556990277523902868076593176875 : Int) * 1) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2519186044071299392311676521710469454936940564598596755625874247918307933755175875625781483322357077108756114786459349 : Int) * 1 * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G022082F03AtanDown ^ 2)) * q11EdgeS003G022082F03AtanH1)) = N3.frac (2519186044071299392311676521710469454936940564598596755625874247918307933755175875625781483322357077108756114786459349) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (2519186044071299392311676521710469454936940564598596755625874247918307933755175875625781483322357077108756114786459349 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2519186044071299392311676521710469454936940564598596755625874247918307933755175875625781483322357077108756114786459349 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G022082F03AtanDown ^ 2)) * q11EdgeS003G022082F03AtanH1)) = q11EdgeS003G022082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082F03AtanDown ^ 2) 0 5 q11EdgeS003G022082F03AtanH1 q11EdgeS003G022082F03AtanH0 q11EdgeS003G022082F03AtanH1_exact hBridge33
theorem q11EdgeS003G022082F03AtanP0_exact : (q11EdgeS003G022082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G022082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G022082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G022082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ef53c1c112b24445 : q11EdgeS003G022082F03AtanP1 = N3.frac (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G022082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F03AtanP1_exact : (q11EdgeS003G022082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G022082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G022082F03AtanP1 = N3.frac (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ef53c1c112b24445
  have hBridge2 : q11EdgeS003G022082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G022082F03AtanDown = N3.frac (30261710325) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30261710325 : Int) * (30261710325 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (915771111794211605625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanDown) = N3.frac (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F03AtanDown ^ 2) = (q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanDown) := pow_two q11EdgeS003G022082F03AtanDown
  have hBridge10 : (q11EdgeS003G022082F03AtanDown ^ 2) = N3.frac (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (915771111794211605625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (915771111794211605625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F03AtanP0 * (q11EdgeS003G022082F03AtanDown ^ 2)) = N3.frac (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (915771111794211605625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (915771111794211605625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082F03AtanP0 * (q11EdgeS003G022082F03AtanDown ^ 2)) = q11EdgeS003G022082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F03AtanDown ^ 2) 0 q11EdgeS003G022082F03AtanP0 q11EdgeS003G022082F03AtanP1 q11EdgeS003G022082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2b39799e0f3965d4 : q11EdgeS003G022082F03AtanP2 = N3.frac (838636729196806410535372273259440531640625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G022082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F03AtanP2_exact : (q11EdgeS003G022082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G022082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G022082F03AtanP2 = N3.frac (838636729196806410535372273259440531640625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2b39799e0f3965d4
  have hBridge2 : q11EdgeS003G022082F03AtanP1 = N3.frac (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ef53c1c112b24445
  have hBridge3 : q11EdgeS003G022082F03AtanDown = N3.frac (30261710325) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30261710325 : Int) * (30261710325 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (915771111794211605625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanDown) = N3.frac (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F03AtanDown ^ 2) = (q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanDown) := pow_two q11EdgeS003G022082F03AtanDown
  have hBridge10 : (q11EdgeS003G022082F03AtanDown ^ 2) = N3.frac (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (915771111794211605625 : Int) * (915771111794211605625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (838636729196806410535372273259440531640625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F03AtanP1 * (q11EdgeS003G022082F03AtanDown ^ 2)) = N3.frac (838636729196806410535372273259440531640625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (838636729196806410535372273259440531640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (838636729196806410535372273259440531640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082F03AtanP1 * (q11EdgeS003G022082F03AtanDown ^ 2)) = q11EdgeS003G022082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F03AtanDown ^ 2) 1 q11EdgeS003G022082F03AtanP1 q11EdgeS003G022082F03AtanP2 q11EdgeS003G022082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7f97108560f0f429 : q11EdgeS003G022082F03AtanP3 = N3.frac (767999289888020567459393907414984375901452325807879396728515625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G022082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F03AtanP3_exact : (q11EdgeS003G022082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G022082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G022082F03AtanP3 = N3.frac (767999289888020567459393907414984375901452325807879396728515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7f97108560f0f429
  have hBridge2 : q11EdgeS003G022082F03AtanP2 = N3.frac (838636729196806410535372273259440531640625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2b39799e0f3965d4
  have hBridge3 : q11EdgeS003G022082F03AtanDown = N3.frac (30261710325) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30261710325 : Int) * (30261710325 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (915771111794211605625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanDown) = N3.frac (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F03AtanDown ^ 2) = (q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanDown) := pow_two q11EdgeS003G022082F03AtanDown
  have hBridge10 : (q11EdgeS003G022082F03AtanDown ^ 2) = N3.frac (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (838636729196806410535372273259440531640625 : Int) * (915771111794211605625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (767999289888020567459393907414984375901452325807879396728515625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F03AtanP2 * (q11EdgeS003G022082F03AtanDown ^ 2)) = N3.frac (767999289888020567459393907414984375901452325807879396728515625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (767999289888020567459393907414984375901452325807879396728515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (767999289888020567459393907414984375901452325807879396728515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082F03AtanP2 * (q11EdgeS003G022082F03AtanDown ^ 2)) = q11EdgeS003G022082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F03AtanDown ^ 2) 2 q11EdgeS003G022082F03AtanP2 q11EdgeS003G022082F03AtanP3 q11EdgeS003G022082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6fb2410d69398979 : q11EdgeS003G022082F03AtanP4 = N3.frac (703311563557917609793964247315000242164311957287596696145349040239220141754150390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G022082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F03AtanP4_exact : (q11EdgeS003G022082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G022082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G022082F03AtanP4 = N3.frac (703311563557917609793964247315000242164311957287596696145349040239220141754150390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6fb2410d69398979
  have hBridge2 : q11EdgeS003G022082F03AtanP3 = N3.frac (767999289888020567459393907414984375901452325807879396728515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7f97108560f0f429
  have hBridge3 : q11EdgeS003G022082F03AtanDown = N3.frac (30261710325) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30261710325 : Int) * (30261710325 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (915771111794211605625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanDown) = N3.frac (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F03AtanDown ^ 2) = (q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanDown) := pow_two q11EdgeS003G022082F03AtanDown
  have hBridge10 : (q11EdgeS003G022082F03AtanDown ^ 2) = N3.frac (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (767999289888020567459393907414984375901452325807879396728515625 : Int) * (915771111794211605625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (703311563557917609793964247315000242164311957287596696145349040239220141754150390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F03AtanP3 * (q11EdgeS003G022082F03AtanDown ^ 2)) = N3.frac (703311563557917609793964247315000242164311957287596696145349040239220141754150390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (703311563557917609793964247315000242164311957287596696145349040239220141754150390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (703311563557917609793964247315000242164311957287596696145349040239220141754150390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082F03AtanP3 * (q11EdgeS003G022082F03AtanDown ^ 2)) = q11EdgeS003G022082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F03AtanDown ^ 2) 3 q11EdgeS003G022082F03AtanP3 q11EdgeS003G022082F03AtanP4 q11EdgeS003G022082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_eb2230033323b8bc : q11EdgeS003G022082F03AtanP5 = N3.frac (644072412497159528515446102413863109025971943152428997619724300005697244612219554964144120121002197265625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G022082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F03AtanP5_exact : (q11EdgeS003G022082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G022082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G022082F03AtanP5 = N3.frac (644072412497159528515446102413863109025971943152428997619724300005697244612219554964144120121002197265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_eb2230033323b8bc
  have hBridge2 : q11EdgeS003G022082F03AtanP4 = N3.frac (703311563557917609793964247315000242164311957287596696145349040239220141754150390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6fb2410d69398979
  have hBridge3 : q11EdgeS003G022082F03AtanDown = N3.frac (30261710325) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30261710325 : Int) * (30261710325 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (915771111794211605625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanDown) = N3.frac (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F03AtanDown ^ 2) = (q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanDown) := pow_two q11EdgeS003G022082F03AtanDown
  have hBridge10 : (q11EdgeS003G022082F03AtanDown ^ 2) = N3.frac (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (703311563557917609793964247315000242164311957287596696145349040239220141754150390625 : Int) * (915771111794211605625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (644072412497159528515446102413863109025971943152428997619724300005697244612219554964144120121002197265625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F03AtanP4 * (q11EdgeS003G022082F03AtanDown ^ 2)) = N3.frac (644072412497159528515446102413863109025971943152428997619724300005697244612219554964144120121002197265625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (644072412497159528515446102413863109025971943152428997619724300005697244612219554964144120121002197265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (644072412497159528515446102413863109025971943152428997619724300005697244612219554964144120121002197265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082F03AtanP4 * (q11EdgeS003G022082F03AtanDown ^ 2)) = q11EdgeS003G022082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F03AtanDown ^ 2) 4 q11EdgeS003G022082F03AtanP4 q11EdgeS003G022082F03AtanP5 q11EdgeS003G022082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_258d41043aefabee : q11EdgeS003G022082F03AtanP6 = N3.frac (589822909268503850640962642762183622765890862314000352296123136048285211505525071316549099290423477568586592733860015869140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G022082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F03AtanP6_exact : (q11EdgeS003G022082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G022082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G022082F03AtanP6 = N3.frac (589822909268503850640962642762183622765890862314000352296123136048285211505525071316549099290423477568586592733860015869140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_258d41043aefabee
  have hBridge2 : q11EdgeS003G022082F03AtanP5 = N3.frac (644072412497159528515446102413863109025971943152428997619724300005697244612219554964144120121002197265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_eb2230033323b8bc
  have hBridge3 : q11EdgeS003G022082F03AtanDown = N3.frac (30261710325) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30261710325 : Int) * (30261710325 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (915771111794211605625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanDown) = N3.frac (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F03AtanDown ^ 2) = (q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanDown) := pow_two q11EdgeS003G022082F03AtanDown
  have hBridge10 : (q11EdgeS003G022082F03AtanDown ^ 2) = N3.frac (915771111794211605625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (644072412497159528515446102413863109025971943152428997619724300005697244612219554964144120121002197265625 : Int) * (915771111794211605625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (589822909268503850640962642762183622765890862314000352296123136048285211505525071316549099290423477568586592733860015869140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F03AtanP5 * (q11EdgeS003G022082F03AtanDown ^ 2)) = N3.frac (589822909268503850640962642762183622765890862314000352296123136048285211505525071316549099290423477568586592733860015869140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (589822909268503850640962642762183622765890862314000352296123136048285211505525071316549099290423477568586592733860015869140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (589822909268503850640962642762183622765890862314000352296123136048285211505525071316549099290423477568586592733860015869140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082F03AtanP5 * (q11EdgeS003G022082F03AtanDown ^ 2)) = q11EdgeS003G022082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F03AtanDown ^ 2) 5 q11EdgeS003G022082F03AtanP5 q11EdgeS003G022082F03AtanP6 q11EdgeS003G022082F03AtanP5_exact hBridge19
def q11EdgeS003G022082F03AtanSeries : QI := ⟨((299527516459579571579148139129952093028502692603508315796976680150552587568637611607946905602010699618074825814889369786478758401216422536717036611068475 : Rat) / (13 * 2 ^ 507)), ((299527516464533553951333622685014651963926661011819253980162235917483498971215785999614635940647336727581298287195393097947115447513082060233058059918789 : Rat) / (13 * 2 ^ 507))⟩
def q11EdgeS003G022082F03AtanShifted : QI := ⟨((299527516459579571579148139129952093028502692603508315796976680150552587568637611607946905602010699618074825814889369786478758401216422536717036611068475 : Rat) / (13 * 2 ^ 507)), ((299527516464533553951333622685014651963926661011819253980162235917483498971215785999614635940647336727581298287195393097947115447513082060233058059918789 : Rat) / (13 * 2 ^ 507))⟩
def q11EdgeS003G022082F03AtanPositive : QI := ⟨((787399054409754460155163082135577133195628490184517299741689927806740567685443922674510754878978888555471058049060769893340916950474205203761897065216563298242211094347 : Rat) / (1239776611328125 * 2 ^ 507)), ((787399054410226908732988637308760427424557409660636967093377170084840506121101343650599046383335609423213146332643223229957789190372692229434114341151934742010110927029 : Rat) / (1239776611328125 * 2 ^ 507))⟩
def q11EdgeS003G022082F03AtanValue : QI := ⟨((833323211971 : Rat) / 549755813888), ((208330802993 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_eb49df2bb5f30338 : q11EdgeS003G022082F03AtanSeries.lo = N3.frac (299527516459579571579148139129952093028502692603508315796976680150552587568637611607946905602010699618074825814889369786478758401216422536717036611068475) (((13 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_54b7dab073ed9322 : q11EdgeS003G022082F03AtanSeries.hi = N3.frac (299527516464533553951333622685014651963926661011819253980162235917483498971215785999614635940647336727581298287195393097947115447513082060233058059918789) (((13 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F03AtanSeries_exact : atser q11EdgeS003G022082F03AtanRatio = q11EdgeS003G022082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G022082F03AtanRatio q11EdgeS003G022082F03AtanDown q11EdgeS003G022082F03AtanUp q11EdgeS003G022082F03AtanH0 q11EdgeS003G022082F03AtanP6 q11EdgeS003G022082F03AtanSeries
    q11EdgeS003G022082F03AtanDown_exact q11EdgeS003G022082F03AtanUp_exact q11EdgeS003G022082F03AtanH0_exact q11EdgeS003G022082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082F03AtanDown = N3.frac (30261710325) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G022082F03AtanUp = N3.frac (60523420651) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G022082F03AtanH0 = N3.frac (2519186044071299392311676521710469454936940564598596755625874247918307933755175875625781483322357077108756114786459349) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_edb0c5bece19bd15
  have hBridge7 : q11EdgeS003G022082F03AtanP6 = N3.frac (589822909268503850640962642762183622765890862314000352296123136048285211505525071316549099290423477568586592733860015869140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_258d41043aefabee
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (30261710325 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30261710325 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G022082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt15 : (30261710325 : Int) * (2519186044071299392311676521710469454936940564598596755625874247918307933755175875625781483322357077108756114786459349 : Int) * (((1 * 2 ^ 429 : Nat) : Int) : Int) = (76234878320468345856484487015105800165062336507624684920235020565381068955448421817615627350049988463678866066740282051826078425 : Int) * 549755813888 * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanH0) = N3.frac (76234878320468345856484487015105800165062336507624684920235020565381068955448421817615627350049988463678866066740282051826078425) (((1 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (30261710325 : Int) * (589822909268503850640962642762183622765890862314000352296123136048285211505525071316549099290423477568586592733860015869140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (17849050023332221174243877074415658656600464565910737853133226963623772283561556845206375221366458324759702788990821619331836700439453125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanP6) = N3.frac (17849050023332221174243877074415658656600464565910737853133226963623772283561556845206375221366458324759702788990821619331836700439453125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17849050023332221174243877074415658656600464565910737853133226963623772283561556845206375221366458324759702788990821619331836700439453125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (17849050023332221174243877074415658656600464565910737853133226963623772283561556845206375221366458324759702788990821619331836700439453125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanP6) / (13 : Rat)) = N3.frac (17849050023332221174243877074415658656600464565910737853133226963623772283561556845206375221366458324759702788990821619331836700439453125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : ((76234878320468345856484487015105800165062336507624684920235020565381068955448421817615627350049988463678866066740282051826078425 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (17849050023332221174243877074415658656600464565910737853133226963623772283561556845206375221366458324759702788990821619331836700439453125 : Int) * ((1 * 2 ^ 429 : Nat) : Int)) * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (299527516459579571579148139129952093028502692603508315796976680150552587568637611607946905602010699618074825814889369786478758401216422536717036611068475 : Int) * ((1 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanH0) - ((q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanP6) / (13 : Rat))) = N3.frac (299527516459579571579148139129952093028502692603508315796976680150552587568637611607946905602010699618074825814889369786478758401216422536717036611068475) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : ((76234878320468345856484487015105800165062336507624684920235020565381068955448421817615627350049988463678866066740282051826078425 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (17849050023332221174243877074415658656600464565910737853133226963623772283561556845206375221366458324759702788990821619331836700439453125 : Int) * ((1 * 2 ^ 429 : Nat) : Int)) * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (299527516459579607277248185794394441516256841434825628997905811972028293835091538855491472725124390030825268547806019305884336382859661200390437489974725 : Int) * ((1 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanH0) + ((q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanP6) / (13 : Rat))) = N3.frac (299527516459579607277248185794394441516256841434825628997905811972028293835091538855491472725124390030825268547806019305884336382859661200390437489974725) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((60523420651 : Int) * 549755813888 - (30261710325 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G022082F03AtanUp - q11EdgeS003G022082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt47 : ((299527516459579607277248185794394441516256841434825628997905811972028293835091538855491472725124390030825268547806019305884336382859661200390437489974725 : Int) * 1099511627776 + (1 : Int) * ((13 * 2 ^ 507 : Nat) : Int)) * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (299527516464533553951333622685014651963926661011819253980162235917483498971215785999614635940647336727581298287195393097947115447513082060233058059918789 : Int) * ((13 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanH0) + ((q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G022082F03AtanUp - q11EdgeS003G022082F03AtanDown)) = N3.frac (299527516464533553951333622685014651963926661011819253980162235917483498971215785999614635940647336727581298287195393097947115447513082060233058059918789) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G022082F03AtanSeries.lo = N3.frac (299527516459579571579148139129952093028502692603508315796976680150552587568637611607946905602010699618074825814889369786478758401216422536717036611068475) (((13 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb49df2bb5f30338
  have hBridge52 : q11EdgeS003G022082F03AtanSeries.hi = N3.frac (299527516464533553951333622685014651963926661011819253980162235917483498971215785999614635940647336727581298287195393097947115447513082060233058059918789) (((13 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_54b7dab073ed9322
  have hInt53 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt54 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt55 : (299527516459579571579148139129952093028502692603508315796976680150552587568637611607946905602010699618074825814889369786478758401216422536717036611068475 : Int) * ((13 * 2 ^ 507 : Nat) : Int) = (299527516459579571579148139129952093028502692603508315796976680150552587568637611607946905602010699618074825814889369786478758401216422536717036611068475 : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanH0) - ((q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanP6) / (13 : Rat))) = q11EdgeS003G022082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt58 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt59 : (299527516464533553951333622685014651963926661011819253980162235917483498971215785999614635940647336727581298287195393097947115447513082060233058059918789 : Int) * ((13 * 2 ^ 507 : Nat) : Int) = (299527516464533553951333622685014651963926661011819253980162235917483498971215785999614635940647336727581298287195393097947115447513082060233058059918789 : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanH0) + ((q11EdgeS003G022082F03AtanDown * q11EdgeS003G022082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G022082F03AtanUp - q11EdgeS003G022082F03AtanDown)) = q11EdgeS003G022082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_81ecf80e7f52b19f : q11EdgeS003G022082F03AtanShifted.lo = N3.frac (299527516459579571579148139129952093028502692603508315796976680150552587568637611607946905602010699618074825814889369786478758401216422536717036611068475) (((13 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_423b07547e343827 : q11EdgeS003G022082F03AtanShifted.hi = N3.frac (299527516464533553951333622685014651963926661011819253980162235917483498971215785999614635940647336727581298287195393097947115447513082060233058059918789) (((13 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F03AtanShifted_exact : atanS q11EdgeS003G022082F03AtanReduced = q11EdgeS003G022082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G022082F03AtanReduced q11EdgeS003G022082F03AtanRatio q11EdgeS003G022082F03AtanIndex q11EdgeS003G022082F03AtanSeries q11EdgeS003G022082F03AtanShifted
    q11EdgeS003G022082F03AtanIndex_exact q11EdgeS003G022082F03AtanRatio_exact q11EdgeS003G022082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082F03AtanSeries.lo = N3.frac (299527516459579571579148139129952093028502692603508315796976680150552587568637611607946905602010699618074825814889369786478758401216422536717036611068475) (((13 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb49df2bb5f30338
  have hBridge5 : q11EdgeS003G022082F03AtanSeries.hi = N3.frac (299527516464533553951333622685014651963926661011819253980162235917483498971215785999614635940647336727581298287195393097947115447513082060233058059918789) (((13 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_54b7dab073ed9322
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt8 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt9 : ((0 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (299527516459579571579148139129952093028502692603508315796976680150552587568637611607946905602010699618074825814889369786478758401216422536717036611068475 : Int) * 1) * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (299527516459579571579148139129952093028502692603508315796976680150552587568637611607946905602010699618074825814889369786478758401216422536717036611068475 : Int) * 1 * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G022082F03AtanSeries.lo) = N3.frac (299527516459579571579148139129952093028502692603508315796976680150552587568637611607946905602010699618074825814889369786478758401216422536717036611068475) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt13 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt14 : ((0 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (299527516464533553951333622685014651963926661011819253980162235917483498971215785999614635940647336727581298287195393097947115447513082060233058059918789 : Int) * 1) * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (299527516464533553951333622685014651963926661011819253980162235917483498971215785999614635940647336727581298287195393097947115447513082060233058059918789 : Int) * 1 * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G022082F03AtanSeries.hi) = N3.frac (299527516464533553951333622685014651963926661011819253980162235917483498971215785999614635940647336727581298287195393097947115447513082060233058059918789) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G022082F03AtanShifted.lo = N3.frac (299527516459579571579148139129952093028502692603508315796976680150552587568637611607946905602010699618074825814889369786478758401216422536717036611068475) (((13 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_81ecf80e7f52b19f
  have hBridge17 : q11EdgeS003G022082F03AtanShifted.hi = N3.frac (299527516464533553951333622685014651963926661011819253980162235917483498971215785999614635940647336727581298287195393097947115447513082060233058059918789) (((13 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_423b07547e343827
  have hInt18 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt19 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt20 : (299527516459579571579148139129952093028502692603508315796976680150552587568637611607946905602010699618074825814889369786478758401216422536717036611068475 : Int) * ((13 * 2 ^ 507 : Nat) : Int) = (299527516459579571579148139129952093028502692603508315796976680150552587568637611607946905602010699618074825814889369786478758401216422536717036611068475 : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G022082F03AtanSeries.lo) = q11EdgeS003G022082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt23 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt24 : (299527516464533553951333622685014651963926661011819253980162235917483498971215785999614635940647336727581298287195393097947115447513082060233058059918789 : Int) * ((13 * 2 ^ 507 : Nat) : Int) = (299527516464533553951333622685014651963926661011819253980162235917483498971215785999614635940647336727581298287195393097947115447513082060233058059918789 : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G022082F03AtanSeries.hi) = q11EdgeS003G022082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G022082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_11ae1d2a78448866 : q11EdgeS003G022082F03AtanPositive.lo = N3.frac (787399054409754460155163082135577133195628490184517299741689927806740567685443922674510754878978888555471058049060769893340916950474205203761897065216563298242211094347) (((1239776611328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d02629e0eb75347c : q11EdgeS003G022082F03AtanPositive.hi = N3.frac (787399054410226908732988637308760427424557409660636967093377170084840506121101343650599046383335609423213146332643223229957789190372692229434114341151934742010110927029) (((1239776611328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F03AtanPositive_exact : atanP q11EdgeS003G022082F03AtanMagnitude = q11EdgeS003G022082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G022082F03AtanMagnitude q11EdgeS003G022082F03AtanReduced q11EdgeS003G022082F03AtanShifted q11EdgeS003G022082F03AtanPositive
    q11EdgeS003G022082F03AtanReduced_exact q11EdgeS003G022082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082F03AtanMagnitude = N3.frac (29877553464358299083229) (1644631753450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt7 : (1 : Int) * 1644631753450000000000 < (29877553464358299083229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28232921710908299083228 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G022082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G022082F03AtanShifted.lo = N3.frac (299527516459579571579148139129952093028502692603508315796976680150552587568637611607946905602010699618074825814889369786478758401216422536717036611068475) (((13 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_81ecf80e7f52b19f
  have hBridge24 : q11EdgeS003G022082F03AtanShifted.hi = N3.frac (299527516464533553951333622685014651963926661011819253980162235917483498971215785999614635940647336727581298287195393097947115447513082060233058059918789) (((13 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_423b07547e343827
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1239776611328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt33 : ((157079632679489661923 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (299527516464533553951333622685014651963926661011819253980162235917483498971215785999614635940647336727581298287195393097947115447513082060233058059918789 : Int) * 100000000000000000000) * (((1239776611328125 * 2 ^ 507 : Nat) : Int) : Int) = (787399054409754460155163082135577133195628490184517299741689927806740567685443922674510754878978888555471058049060769893340916950474205203761897065216563298242211094347 : Int) * 100000000000000000000 * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G022082F03AtanShifted.hi) = N3.frac (787399054409754460155163082135577133195628490184517299741689927806740567685443922674510754878978888555471058049060769893340916950474205203761897065216563298242211094347) (((1239776611328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt42 : (((1239776611328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt43 : ((314159265358979323847 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (299527516459579571579148139129952093028502692603508315796976680150552587568637611607946905602010699618074825814889369786478758401216422536717036611068475 : Int) * 200000000000000000000) * (((1239776611328125 * 2 ^ 507 : Nat) : Int) : Int) = (787399054410226908732988637308760427424557409660636967093377170084840506121101343650599046383335609423213146332643223229957789190372692229434114341151934742010110927029 : Int) * 200000000000000000000 * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G022082F03AtanShifted.lo) = N3.frac (787399054410226908732988637308760427424557409660636967093377170084840506121101343650599046383335609423213146332643223229957789190372692229434114341151934742010110927029) (((1239776611328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G022082F03AtanPositive.lo = N3.frac (787399054409754460155163082135577133195628490184517299741689927806740567685443922674510754878978888555471058049060769893340916950474205203761897065216563298242211094347) (((1239776611328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_11ae1d2a78448866
  have hBridge46 : q11EdgeS003G022082F03AtanPositive.hi = N3.frac (787399054410226908732988637308760427424557409660636967093377170084840506121101343650599046383335609423213146332643223229957789190372692229434114341151934742010110927029) (((1239776611328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d02629e0eb75347c
  have hInt47 : (((1239776611328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt48 : (((1239776611328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt49 : (787399054409754460155163082135577133195628490184517299741689927806740567685443922674510754878978888555471058049060769893340916950474205203761897065216563298242211094347 : Int) * ((1239776611328125 * 2 ^ 507 : Nat) : Int) = (787399054409754460155163082135577133195628490184517299741689927806740567685443922674510754878978888555471058049060769893340916950474205203761897065216563298242211094347 : Int) * ((1239776611328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G022082F03AtanShifted.hi) = q11EdgeS003G022082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((1239776611328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt52 : (((1239776611328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt53 : (787399054410226908732988637308760427424557409660636967093377170084840506121101343650599046383335609423213146332643223229957789190372692229434114341151934742010110927029 : Int) * ((1239776611328125 * 2 ^ 507 : Nat) : Int) = (787399054410226908732988637308760427424557409660636967093377170084840506121101343650599046383335609423213146332643223229957789190372692229434114341151934742010110927029 : Int) * ((1239776611328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G022082F03AtanShifted.lo) = q11EdgeS003G022082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G022082F03AtanValue_exact : atanI q11EdgeS003G022082F03AtanArgument = q11EdgeS003G022082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G022082F03AtanArgument q11EdgeS003G022082F03AtanMagnitude q11EdgeS003G022082F03AtanPositive q11EdgeS003G022082F03AtanValue
    q11EdgeS003G022082F03AtanMagnitude_exact q11EdgeS003G022082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082F03AtanArgument = N3.frac (29877553464358299083229) (1644631753450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt7 : (0 : Int) * 1644631753450000000000 ≤ (29877553464358299083229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29877553464358299083229 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G022082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G022082F03AtanPositive.lo = N3.frac (787399054409754460155163082135577133195628490184517299741689927806740567685443922674510754878978888555471058049060769893340916950474205203761897065216563298242211094347) (((1239776611328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_11ae1d2a78448866
  have hBridge10 : q11EdgeS003G022082F03AtanPositive.hi = N3.frac (787399054410226908732988637308760427424557409660636967093377170084840506121101343650599046383335609423213146332643223229957789190372692229434114341151934742010110927029) (((1239776611328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d02629e0eb75347c
  have hInt11 : 0 < ((1239776611328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1239776611328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt12 : (1666646423942 : Int) * ((1239776611328125 * 2 ^ 507 : Nat) : Int) ≤ (787399054409754460155163082135577133195628490184517299741689927806740567685443922674510754878978888555471058049060769893340916950474205203761897065216563298242211094347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 395205251820976346610013875273747422574223052180708280479268257235647831784654896007291944861869265896375776680446645899785524179547948338112655018032879858876281782272 rfl
  have hInt13 : (787399054409754460155163082135577133195628490184517299741689927806740567685443922674510754878978888555471058049060769893340916950474205203761897065216563298242211094347 : Int) * 1099511627776 < ((1666646423942 : Int)+1) * ((1239776611328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 124253706951604760691883903763835450702343678758742919023695460846014025554954103180726990687895798104619424658155416150017018973485622336854030268367120141123718217727 rfl
  have hBridge14 : (rdn q11EdgeS003G022082F03AtanPositive.lo) = N3.frac (1666646423942) 1099511627776 := root129_rdn_cert (1666646423942 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((1239776611328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1239776611328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt16 : ((1666646423944 : Int)-1) * ((1239776611328125 * 2 ^ 507 : Nat) : Int) < (787399054410226908732988637308760427424557409660636967093377170084840506121101343650599046383335609423213146332643223229957789190372692229434114341151934742010110927029 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 395208997893827626345777517495747591486820931262539898222454324949063952557970061869322966368874900322621740197024245206595623622990695345994778844063675627980145557503 rfl
  have hInt17 : (787399054410226908732988637308760427424557409660636967093377170084840506121101343650599046383335609423213146332643223229957789190372692229434114341151934742010110927029 : Int) * 1099511627776 ≤ (1666646423944 : Int) * ((1239776611328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 124249960878753480956120261541835281789745799676911301280509393132597904781638937318695969180890163678373461141577816843206919530042875328971906442336324372019854442496 rfl
  have hBridge18 : (rup q11EdgeS003G022082F03AtanPositive.hi) = N3.frac (1666646423944) 1099511627776 := root129_rup_cert (1666646423944 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G022082F03AtanValue.lo = N3.frac (833323211971) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G022082F03AtanValue.hi = N3.frac (208330802993) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1666646423942 : Int) * 549755813888 = (833323211971 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G022082F03AtanPositive.lo) = q11EdgeS003G022082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1666646423944 : Int) * 137438953472 = (208330802993 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G022082F03AtanPositive.hi) = q11EdgeS003G022082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G022082F03 : EV := ⟨⟨((2742946301101 : Rat) / 549755813888), ((2742946301105 : Rat) / 549755813888)⟩, ⟨((1944773225151 : Rat) / 1099511627776), ((30387081643 : Rat) / 17179869184)⟩, ⟨((833323211971 : Rat) / 549755813888), ((208330802993 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G022082F03AtU_exact : edge q11EdgeS003G022082F03U q11EdgeS003G022082Y = q11EdgeS003G022082F03 := by
  refine q11Edge082_exact q11EdgeS003G022082F03U q11EdgeS003G022082Y q11EdgeS003G022082F03LogArgument q11EdgeS003G022082F03AtanArgument q11EdgeS003G022082F03LogValue q11EdgeS003G022082F03AtanValue q11EdgeS003G022082F03
    q11EdgeS003G022082F03LogArgument_exact q11EdgeS003G022082F03AtanArgument_exact q11EdgeS003G022082F03LogValue_exact q11EdgeS003G022082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082F03U = N3.frac (29877553464358299083229) (5103156446461967605000) := rfl
  have hBridge5 : q11EdgeS003G022082Y = N3.frac (328926350690000000) (1020631289292393521) := rfl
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
  have hInt17 : 0 < (5103156446461967605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5103156446461967604999 rfl
  have hInt18 : (0 : Int) * 5103156446461967605000 ≤ (29877553464358299083229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29877553464358299083229 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G022082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1020631289292393521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1020631289292393520 rfl
  have hInt22 : (0 : Int) * 1020631289292393521 ≤ (328926350690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328926350690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G022082F03LogValue.lo = N3.frac (1944773225151) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G022082F03LogValue.hi = N3.frac (30387081643) (8589934592) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1944773225151 : Int) * (1099511627776 : Int) = (1944773225151 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F03LogValue.lo) = N3.frac (1944773225151) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (30387081643 : Int) * (17179869184 : Int) = (30387081643 : Int) * 2 * 8589934592 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F03LogValue.hi) = N3.frac (30387081643) (17179869184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G022082F03AtanValue.lo = N3.frac (833323211971) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G022082F03AtanValue.hi = N3.frac (208330802993) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1944773225151 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (845261597375 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F03LogValue.lo) - (1 : Rat)) = N3.frac (845261597375) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (44887838809959886379594641571840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29877553464358299083229 : Int) * (845261597375 : Int) * (44887838809959886379594641571840 : Int) = (202034788535523688099425140903391 : Int) * 5103156446461967605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F03LogValue.lo) - (1 : Rat))) = N3.frac (202034788535523688099425140903391) (44887838809959886379594641571840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4383578008785145154257289216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (328926350690000000 : Int) * (833323211971 : Int) * (4383578008785145154257289216 : Int) = (2141421586397580875859296875 : Int) * 1020631289292393521 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G022082Y * q11EdgeS003G022082F03AtanValue.lo) = N3.frac (2141421586397580875859296875) (4383578008785145154257289216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (44887838809959886379594641571840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4383578008785145154257289216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (44887838809959886379594641571840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((202034788535523688099425140903391 : Int) * 4383578008785145154257289216 + (2141421586397580875859296875 : Int) * 44887838809959886379594641571840) * (44887838809959886379594641571840 : Int) = (223962945580234916268224340903391 : Int) * 44887838809959886379594641571840 * 4383578008785145154257289216 := rfl
  have hBridge57 : ((q11EdgeS003G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082F03AtanValue.lo)) = N3.frac (223962945580234916268224340903391) (44887838809959886379594641571840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((30387081643 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (13207212459 : Int) * 17179869184 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F03LogValue.hi) - (1 : Rat)) = N3.frac (13207212459) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (87671560175702903085145784320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29877553464358299083229 : Int) * (13207212459 : Int) * (87671560175702903085145784320000 : Int) = (394599196358911540092070326750111 : Int) * 5103156446461967605000 * 17179869184 := rfl
  have hBridge67 : (q11EdgeS003G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F03LogValue.hi) - (1 : Rat))) = N3.frac (394599196358911540092070326750111) (87671560175702903085145784320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1095894502196286288564322304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (328926350690000000 : Int) * (208330802993 : Int) * (1095894502196286288564322304 : Int) = (535355396600037653243515625 : Int) * 1020631289292393521 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G022082Y * q11EdgeS003G022082F03AtanValue.hi) = N3.frac (535355396600037653243515625) (1095894502196286288564322304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (87671560175702903085145784320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1095894502196286288564322304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (87671560175702903085145784320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((394599196358911540092070326750111 : Int) * 1095894502196286288564322304 + (535355396600037653243515625 : Int) * 87671560175702903085145784320000) * (87671560175702903085145784320000 : Int) = (437427628086914552351551576750111 : Int) * 87671560175702903085145784320000 * 1095894502196286288564322304 := rfl
  have hBridge77 : ((q11EdgeS003G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082F03AtanValue.hi)) = N3.frac (437427628086914552351551576750111) (87671560175702903085145784320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (44887838809959886379594641571840 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5485892602202 : Int) * 44887838809959886379594641571840 ≤ (223962945580234916268224340903391 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37029552355703485355351642996736 rfl
  have hInt80 : (223962945580234916268224340903391 : Int) * 1099511627776 < ((5485892602202 : Int)+1) * 44887838809959886379594641571840 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7858286454256401024242998575103 rfl
  have hBridge81 : (rdn ((q11EdgeS003G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082F03AtanValue.lo))) = N3.frac (5485892602202) 1099511627776 := root129_rdn_cert (5485892602202 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (87671560175702903085145784320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5485892602210 : Int)-1) * 87671560175702903085145784320000 < (437427628086914552351551576750111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28424000030701714362872035803135 rfl
  have hInt84 : (437427628086914552351551576750111 : Int) * 1099511627776 ≤ (5485892602210 : Int) * 87671560175702903085145784320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59247560145001188722273748516864 rfl
  have hBridge85 : (rup ((q11EdgeS003G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082F03AtanValue.hi))) = N3.frac (5485892602210) 1099511627776 := root129_rup_cert (5485892602210 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G022082F03.g.lo = N3.frac (2742946301101) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5485892602202 : Int) * 549755813888 = (2742946301101 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082F03AtanValue.lo))) = q11EdgeS003G022082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G022082F03.g.hi = N3.frac (2742946301105) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5485892602210 : Int) * 549755813888 = (2742946301105 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082F03AtanValue.hi))) = q11EdgeS003G022082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G022082F03.l.lo = N3.frac (1944773225151) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1944773225151 : Int) * 1099511627776 = (1944773225151 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F03LogValue.lo) = q11EdgeS003G022082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G022082F03.l.hi = N3.frac (30387081643) (17179869184) := rfl
  have hInt102 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (30387081643 : Int) * 17179869184 = (30387081643 : Int) * 17179869184 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F03LogValue.hi) = q11EdgeS003G022082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G022082F03.a.lo = N3.frac (833323211971) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (833323211971 : Int) * 549755813888 = (833323211971 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G022082F03AtanValue.lo = q11EdgeS003G022082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G022082F03.a.hi = N3.frac (208330802993) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (208330802993 : Int) * 137438953472 = (208330802993 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G022082F03AtanValue.hi = q11EdgeS003G022082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G022082F03_exact : edge (q11EdgeS003G022082X + frequencyEdge 3) q11EdgeS003G022082Y = q11EdgeS003G022082F03 := by
  rw [q11EdgeS003G022082F03U_exact]
  exact q11EdgeS003G022082F03AtU_exact

end Li2Lean.P0.Q11Data
end
