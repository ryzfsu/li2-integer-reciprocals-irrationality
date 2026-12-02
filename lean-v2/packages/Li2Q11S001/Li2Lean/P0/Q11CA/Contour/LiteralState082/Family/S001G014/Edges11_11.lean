/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G014.Coordinates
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
def q11EdgeS001G014082F02U : Rat := ((61381383049169480461 : Rat) / 12521866988326445000)
def q11EdgeS001G014082F02LogArgument : Rat := ((3769107593447404304399202934804660772521 : Rat) / 156797152873339593881901886338025000000)
def q11EdgeS001G014082F02AtanArgument : Rat := ((61381383049169480461 : Rat) / 1197250357500000000)
theorem q11EdgeS001G014082F02U_exact : q11EdgeS001G014082X + frequencyEdge 2 = q11EdgeS001G014082F02U := by
  have hBridge1 : q11EdgeS001G014082X = N3.frac (30076715578353367961) (12521866988326445000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30076715578353367961 : Int) * 2 + (5 : Int) * 12521866988326445000) * (12521866988326445000 : Int) = (61381383049169480461 : Int) * 12521866988326445000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G014082X + frequencyEdge 2) = N3.frac (61381383049169480461) (12521866988326445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G014082F02U = N3.frac (61381383049169480461) (12521866988326445000) := rfl
  have hInt9 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (61381383049169480461 : Int) * 12521866988326445000 = (61381383049169480461 : Int) * 12521866988326445000 := rfl
  have hBridge12 : (q11EdgeS001G014082X + frequencyEdge 2) = q11EdgeS001G014082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G014082F02LogArgument_exact : q11EdgeS001G014082F02U ^ 2 + q11EdgeS001G014082Y ^ 2 = q11EdgeS001G014082F02LogArgument := by
  have hBridge1 : q11EdgeS001G014082F02U = N3.frac (61381383049169480461) (12521866988326445000) := rfl
  have hInt2 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61381383049169480461 : Int) * (61381383049169480461 : Int) * (156797152873339593881901886338025000000 : Int) = (3767674185028870426592952934804660772521 : Int) * 12521866988326445000 * 12521866988326445000 := rfl
  have hBridge6 : (q11EdgeS001G014082F02U * q11EdgeS001G014082F02U) = N3.frac (3767674185028870426592952934804660772521) (156797152873339593881901886338025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F02U ^ 2) = (q11EdgeS001G014082F02U * q11EdgeS001G014082F02U) := pow_two q11EdgeS001G014082F02U
  have hBridge8 : (q11EdgeS001G014082F02U ^ 2) = N3.frac (3767674185028870426592952934804660772521) (156797152873339593881901886338025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := rfl
  have hInt10 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6271886114933583755276075453521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (239450071500000 : Int) * (239450071500000 : Int) * (6271886114933583755276075453521 : Int) = (57336336741355112250000000000 : Int) * 2504373397665289 * 2504373397665289 := rfl
  have hBridge14 : (q11EdgeS001G014082Y * q11EdgeS001G014082Y) = N3.frac (57336336741355112250000000000) (6271886114933583755276075453521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G014082Y ^ 2) = (q11EdgeS001G014082Y * q11EdgeS001G014082Y) := pow_two q11EdgeS001G014082Y
  have hBridge16 : (q11EdgeS001G014082Y ^ 2) = N3.frac (57336336741355112250000000000) (6271886114933583755276075453521) := hBridge15.trans hBridge14
  have hInt17 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6271886114933583755276075453521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3767674185028870426592952934804660772521 : Int) * 6271886114933583755276075453521 + (57336336741355112250000000000 : Int) * 156797152873339593881901886338025000000) * (156797152873339593881901886338025000000 : Int) = (3769107593447404304399202934804660772521 : Int) * 156797152873339593881901886338025000000 * 6271886114933583755276075453521 := rfl
  have hBridge21 : ((q11EdgeS001G014082F02U ^ 2) + (q11EdgeS001G014082Y ^ 2)) = N3.frac (3769107593447404304399202934804660772521) (156797152873339593881901886338025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G014082F02LogArgument = N3.frac (3769107593447404304399202934804660772521) (156797152873339593881901886338025000000) := rfl
  have hInt23 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3769107593447404304399202934804660772521 : Int) * 156797152873339593881901886338025000000 = (3769107593447404304399202934804660772521 : Int) * 156797152873339593881901886338025000000 := rfl
  have hBridge26 : ((q11EdgeS001G014082F02U ^ 2) + (q11EdgeS001G014082Y ^ 2)) = q11EdgeS001G014082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G014082F02AtanArgument_exact : q11EdgeS001G014082F02U / q11EdgeS001G014082Y = q11EdgeS001G014082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G014082F02U = N3.frac (61381383049169480461) (12521866988326445000) := rfl
  have hBridge2 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := rfl
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (239450071500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61381383049169480461 : Int) * 2504373397665289 * (1197250357500000000 : Int) = (61381383049169480461 : Int) * 12521866988326445000 * (239450071500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G014082F02U / q11EdgeS001G014082Y) = N3.frac (61381383049169480461) (1197250357500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G014082F02AtanArgument = N3.frac (61381383049169480461) (1197250357500000000) := rfl
  have hInt10 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (61381383049169480461 : Int) * 1197250357500000000 = (61381383049169480461 : Int) * 1197250357500000000 := rfl
  have hBridge13 : (q11EdgeS001G014082F02U / q11EdgeS001G014082Y) = q11EdgeS001G014082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G014082F02LogK : Int := 5
def q11EdgeS001G014082F02LogDown : Rat := ((412971627413 : Rat) / 549755813888)
def q11EdgeS001G014082F02LogUp : Rat := ((825943254827 : Rat) / 1099511627776)
def q11EdgeS001G014082F02LogY : Rat := ((-136784186475 : Rat) / 962727441301)
theorem q11EdgeS001G014082F02LogK_exact : logRed q11EdgeS001G014082F02LogArgument = q11EdgeS001G014082F02LogK := by
  have hBridge1 : q11EdgeS001G014082F02LogArgument = N3.frac (3769107593447404304399202934804660772521) (156797152873339593881901886338025000000) := rfl
  have hInt2 : (156797152873339593881901886338025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (39076925138706786204568082598375329881 : Int) * 3769107593447404304399202934804660772521 + (-939335520893368064862231794881588647507 : Int) * 156797152873339593881901886338025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G014082F02LogArgument.num = (3769107593447404304399202934804660772521 : Int) ∧ q11EdgeS001G014082F02LogArgument.den = (156797152873339593881901886338025000000 : Nat) := N3.canonical hInt2 (39076925138706786204568082598375329881) (-939335520893368064862231794881588647507) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3769107593447404304399202934804660772521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3769107593447404304399202934804660772521 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3769107593447404304399202934804660772521 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 156797152873339593881901886338025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (156797152873339593881901886338025000000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 156797152873339593881901886338025000000 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5017508891946867004220860362816800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3769107593447404304399202934804660772521 : Int) * 1 * (5017508891946867004220860362816800000000 : Int) = (3769107593447404304399202934804660772521 : Int) * 156797152873339593881901886338025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G014082F02LogArgument / pow2z (5 : Int)) = N3.frac (3769107593447404304399202934804660772521) (5017508891946867004220860362816800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (5017508891946867004220860362816800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5017508891946867004220860362816799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3769107593447404304399202934804660772521 : Int) * 3 ≤ (4 : Int) * 5017508891946867004220860362816800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8762712787445255103685832646853217682437 rfl
  have hBridge42 : (q11EdgeS001G014082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (5017508891946867004220860362816800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5017508891946867004220860362816799999999 rfl
  have hInt45 : (2 : Int) * 5017508891946867004220860362816800000000 ≤ (3769107593447404304399202934804660772521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1272304996448478904755888078780382317563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G014082F02LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 126 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G014082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G014082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3769107593447404304399202934804660772521 : Int) - (Nat.log2 156797152873339593881901886338025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G014082F02LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G014082F02LogDown_exact : rdn (q11EdgeS001G014082F02LogArgument / pow2z q11EdgeS001G014082F02LogK) = q11EdgeS001G014082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G014082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G014082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G014082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F02LogArgument = N3.frac (3769107593447404304399202934804660772521) (156797152873339593881901886338025000000) := rfl
  have hInt10 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5017508891946867004220860362816800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3769107593447404304399202934804660772521 : Int) * 1 * (5017508891946867004220860362816800000000 : Int) = (3769107593447404304399202934804660772521 : Int) * 156797152873339593881901886338025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F02LogArgument / pow2z q11EdgeS001G014082F02LogK) = N3.frac (3769107593447404304399202934804660772521) (5017508891946867004220860362816800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5017508891946867004220860362816800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (825943254826 : Int) * 5017508891946867004220860362816800000000 ≤ (3769107593447404304399202934804660772521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1245464852435328333069913032181561143296 rfl
  have hInt18 : (3769107593447404304399202934804660772521 : Int) * 1099511627776 < ((825943254826 : Int)+1) * 5017508891946867004220860362816800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3772044039511538671150947330635238856703 rfl
  have hBridge19 : (rdn (q11EdgeS001G014082F02LogArgument / pow2z q11EdgeS001G014082F02LogK)) = N3.frac (825943254826) 1099511627776 := root129_rdn_cert (825943254826 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G014082F02LogDown = N3.frac (412971627413) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825943254826 : Int) * 549755813888 = (412971627413 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G014082F02LogArgument / pow2z q11EdgeS001G014082F02LogK)) = q11EdgeS001G014082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G014082F02LogUp_exact : rup (q11EdgeS001G014082F02LogArgument / pow2z q11EdgeS001G014082F02LogK) = q11EdgeS001G014082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G014082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G014082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G014082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F02LogArgument = N3.frac (3769107593447404304399202934804660772521) (156797152873339593881901886338025000000) := rfl
  have hInt10 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5017508891946867004220860362816800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3769107593447404304399202934804660772521 : Int) * 1 * (5017508891946867004220860362816800000000 : Int) = (3769107593447404304399202934804660772521 : Int) * 156797152873339593881901886338025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F02LogArgument / pow2z q11EdgeS001G014082F02LogK) = N3.frac (3769107593447404304399202934804660772521) (5017508891946867004220860362816800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5017508891946867004220860362816800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((825943254827 : Int)-1) * 5017508891946867004220860362816800000000 < (3769107593447404304399202934804660772521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1245464852435328333069913032181561143295 rfl
  have hInt18 : (3769107593447404304399202934804660772521 : Int) * 1099511627776 ≤ (825943254827 : Int) * 5017508891946867004220860362816800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3772044039511538671150947330635238856704 rfl
  have hBridge19 : (rup (q11EdgeS001G014082F02LogArgument / pow2z q11EdgeS001G014082F02LogK)) = N3.frac (825943254827) 1099511627776 := root129_rup_cert (825943254827 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G014082F02LogUp = N3.frac (825943254827) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825943254827 : Int) * 1099511627776 = (825943254827 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G014082F02LogArgument / pow2z q11EdgeS001G014082F02LogK)) = q11EdgeS001G014082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G014082F02LogY_exact : logCoordinate q11EdgeS001G014082F02LogDown = q11EdgeS001G014082F02LogY := by
  have hBridge1 : q11EdgeS001G014082F02LogDown = N3.frac (412971627413) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((412971627413 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-136784186475 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G014082F02LogDown - (1 : Rat)) = N3.frac (-136784186475) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((412971627413 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (962727441301 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G014082F02LogDown + (1 : Rat)) = N3.frac (962727441301) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (962727441301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (962727441301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-136784186475 : Int) * 549755813888 * (962727441301 : Int) = (-136784186475 : Int) * 549755813888 * (962727441301 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G014082F02LogDown - (1 : Rat)) / (q11EdgeS001G014082F02LogDown + (1 : Rat))) = N3.frac (-136784186475) (962727441301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G014082F02LogDown = ((q11EdgeS001G014082F02LogDown - (1 : Rat)) / (q11EdgeS001G014082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G014082F02LogDown = N3.frac (-136784186475) (962727441301) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G014082F02LogY = N3.frac (-136784186475) (962727441301) := rfl
  have hInt23 : (962727441301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (962727441301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-136784186475 : Int) * 962727441301 = (-136784186475 : Int) * 962727441301 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G014082F02LogDown = q11EdgeS001G014082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G014082F02LogH0 : Rat := ((53023994498935639552667545668941077225453414111564579753512564505091669854932267302750419861897218406137243201019530075452 : Rat) / 52665260308800380031442018090069449766838383690408833845975510618461452880997101246693714300736377690032635272386225651077)
def q11EdgeS001G014082F02LogH1 : Rat := ((57520445546085768493450133519922412363641284950986146104832516074117727226068595429293912648572877 : Rat) / 170466399316120873125287839847544521443982564536019385418279493315174877820124691986010375226442631)
def q11EdgeS001G014082F02LogH2 : Rat := ((62205207806110653964574397199446940006916097828904280218976585709805427552 : Rat) / 306535540858731059801768141425052299185932347611512335772589073816149153385)
def q11EdgeS001G014082F02LogH3 : Rat := ((9600254177787651727889752958454747815668807624711 : Rat) / 66146082643749728536216815524821763516847736700477)
def q11EdgeS001G014082F02LogH4 : Rat := ((10363674611600322562629236 : Rat) / 91757568497163069656687499)
def q11EdgeS001G014082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G014082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G014082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G014082F02LogP1 : Rat := ((18709913669627572925625 : Rat) / 926844126233970400572601)
def q11EdgeS001G014082F02LogP2 : Rat := ((350060869524916712080284863513227521781640625 : Rat) / 859040034334412058911906695127555370348671905201)
def q11EdgeS001G014082F02LogP3 : Rat := ((6549608647925953451472042578094615123767713174663975744443603515625 : Rat) / 796196210022678077407189977727408569314109993796135937071659931989997801)
def q11EdgeS001G014082F02LogP4 : Rat := ((122542612372540762042432188799150315703105068658798179492789556100843152174243316650390625 : Rat) / 737949780589267849027220085920106153437153959030386949862681789243181289264609056216495130850401)
def q11EdgeS001G014082F02LogP5 : Rat := ((2292761698340873349757744095668347306474545988982371582439427271032321455604573304468275806877842044830322265625 : Rat) / 683964419594810130278467767403499347621277710265049790207474163876122764688274042164853432477095814156267990550470463001)
def q11EdgeS001G014082F02LogP6 : Rat := ((42897373440986436074818959690774316307166094808663216801219876613361371189849146518012712917780670820915492172353034079074859619140625 : Rat) / 633928404854476498563896869227980732521697944219591825480418793695582364140558924471623851680531913245600971889812279706960184199719107984835601)
theorem q11EdgeS001G014082F02LogH6_exact : hsum (q11EdgeS001G014082F02LogY ^ 2) 6 0 = q11EdgeS001G014082F02LogH6 := by
  have hBridge1 : q11EdgeS001G014082F02LogY = N3.frac (-136784186475) (962727441301) := rfl
  have hInt2 : (962727441301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962727441301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (926844126233970400572601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136784186475 : Int) * (-136784186475 : Int) * (926844126233970400572601 : Int) = (18709913669627572925625 : Int) * 962727441301 * 962727441301 := rfl
  have hBridge6 : (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogY) = N3.frac (18709913669627572925625) (926844126233970400572601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F02LogY ^ 2) = (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogY) := pow_two q11EdgeS001G014082F02LogY
  have hBridge8 : (q11EdgeS001G014082F02LogY ^ 2) = N3.frac (18709913669627572925625) (926844126233970400572601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G014082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G014082F02LogH5_exact : hsum (q11EdgeS001G014082F02LogY ^ 2) 5 1 = q11EdgeS001G014082F02LogH5 := by
  have hBridge1 : q11EdgeS001G014082F02LogY = N3.frac (-136784186475) (962727441301) := rfl
  have hInt2 : (962727441301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962727441301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (926844126233970400572601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136784186475 : Int) * (-136784186475 : Int) * (926844126233970400572601 : Int) = (18709913669627572925625 : Int) * 962727441301 * 962727441301 := rfl
  have hBridge6 : (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogY) = N3.frac (18709913669627572925625) (926844126233970400572601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F02LogY ^ 2) = (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogY) := pow_two q11EdgeS001G014082F02LogY
  have hBridge8 : (q11EdgeS001G014082F02LogY ^ 2) = N3.frac (18709913669627572925625) (926844126233970400572601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (926844126233970400572601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18709913669627572925625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 926844126233970400572601 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G014082F02LogY ^ 2) * q11EdgeS001G014082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G014082F02LogY ^ 2) * q11EdgeS001G014082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G014082F02LogY ^ 2) * q11EdgeS001G014082F02LogH6)) = q11EdgeS001G014082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082F02LogY ^ 2) 5 0 q11EdgeS001G014082F02LogH6 q11EdgeS001G014082F02LogH5 q11EdgeS001G014082F02LogH6_exact hBridge32
theorem q11EdgeS001G014082F02LogH4_exact : hsum (q11EdgeS001G014082F02LogY ^ 2) 4 2 = q11EdgeS001G014082F02LogH4 := by
  have hBridge1 : q11EdgeS001G014082F02LogY = N3.frac (-136784186475) (962727441301) := rfl
  have hInt2 : (962727441301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962727441301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (926844126233970400572601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136784186475 : Int) * (-136784186475 : Int) * (926844126233970400572601 : Int) = (18709913669627572925625 : Int) * 962727441301 * 962727441301 := rfl
  have hBridge6 : (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogY) = N3.frac (18709913669627572925625) (926844126233970400572601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F02LogY ^ 2) = (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogY) := pow_two q11EdgeS001G014082F02LogY
  have hBridge8 : (q11EdgeS001G014082F02LogY ^ 2) = N3.frac (18709913669627572925625) (926844126233970400572601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F02LogH4 = N3.frac (10363674611600322562629236) (91757568497163069656687499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (926844126233970400572601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10195285388573674406298611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18709913669627572925625 : Int) * (1 : Int) * (10195285388573674406298611 : Int) = (18709913669627572925625 : Int) * 926844126233970400572601 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G014082F02LogY ^ 2) * q11EdgeS001G014082F02LogH5) = N3.frac (18709913669627572925625) (10195285388573674406298611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10195285388573674406298611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91757568497163069656687499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10195285388573674406298611 + (18709913669627572925625 : Int) * 9) * (91757568497163069656687499 : Int) = (10363674611600322562629236 : Int) * 9 * 10195285388573674406298611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G014082F02LogY ^ 2) * q11EdgeS001G014082F02LogH5)) = N3.frac (10363674611600322562629236) (91757568497163069656687499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91757568497163069656687499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91757568497163069656687499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10363674611600322562629236 : Int) * 91757568497163069656687499 = (10363674611600322562629236 : Int) * 91757568497163069656687499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G014082F02LogY ^ 2) * q11EdgeS001G014082F02LogH5)) = q11EdgeS001G014082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082F02LogY ^ 2) 4 1 q11EdgeS001G014082F02LogH5 q11EdgeS001G014082F02LogH4 q11EdgeS001G014082F02LogH5_exact hBridge32
theorem q11EdgeS001G014082F02LogH3_exact : hsum (q11EdgeS001G014082F02LogY ^ 2) 3 3 = q11EdgeS001G014082F02LogH3 := by
  have hBridge1 : q11EdgeS001G014082F02LogY = N3.frac (-136784186475) (962727441301) := rfl
  have hInt2 : (962727441301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962727441301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (926844126233970400572601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136784186475 : Int) * (-136784186475 : Int) * (926844126233970400572601 : Int) = (18709913669627572925625 : Int) * 962727441301 * 962727441301 := rfl
  have hBridge6 : (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogY) = N3.frac (18709913669627572925625) (926844126233970400572601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F02LogY ^ 2) = (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogY) := pow_two q11EdgeS001G014082F02LogY
  have hBridge8 : (q11EdgeS001G014082F02LogY ^ 2) = N3.frac (18709913669627572925625) (926844126233970400572601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F02LogH3 = N3.frac (9600254177787651727889752958454747815668807624711) (66146082643749728536216815524821763516847736700477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082F02LogH4 = N3.frac (10363674611600322562629236) (91757568497163069656687499) := rfl
  have hInt19 : (926844126233970400572601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91757568497163069656687499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9449440377678532648030973646403109073835390957211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18709913669627572925625 : Int) * (10363674611600322562629236 : Int) * (9449440377678532648030973646403109073835390957211 : Int) = (21544828587017011408397044578805534547630952500 : Int) * 926844126233970400572601 * 91757568497163069656687499 := rfl
  have hBridge23 : ((q11EdgeS001G014082F02LogY ^ 2) * q11EdgeS001G014082F02LogH4) = N3.frac (21544828587017011408397044578805534547630952500) (9449440377678532648030973646403109073835390957211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9449440377678532648030973646403109073835390957211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (66146082643749728536216815524821763516847736700477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9449440377678532648030973646403109073835390957211 + (21544828587017011408397044578805534547630952500 : Int) * 7) * (66146082643749728536216815524821763516847736700477 : Int) = (9600254177787651727889752958454747815668807624711 : Int) * 7 * 9449440377678532648030973646403109073835390957211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G014082F02LogY ^ 2) * q11EdgeS001G014082F02LogH4)) = N3.frac (9600254177787651727889752958454747815668807624711) (66146082643749728536216815524821763516847736700477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66146082643749728536216815524821763516847736700477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (66146082643749728536216815524821763516847736700477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9600254177787651727889752958454747815668807624711 : Int) * 66146082643749728536216815524821763516847736700477 = (9600254177787651727889752958454747815668807624711 : Int) * 66146082643749728536216815524821763516847736700477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G014082F02LogY ^ 2) * q11EdgeS001G014082F02LogH4)) = q11EdgeS001G014082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082F02LogY ^ 2) 3 2 q11EdgeS001G014082F02LogH4 q11EdgeS001G014082F02LogH3 q11EdgeS001G014082F02LogH4_exact hBridge32
theorem q11EdgeS001G014082F02LogH2_exact : hsum (q11EdgeS001G014082F02LogY ^ 2) 2 4 = q11EdgeS001G014082F02LogH2 := by
  have hBridge1 : q11EdgeS001G014082F02LogY = N3.frac (-136784186475) (962727441301) := rfl
  have hInt2 : (962727441301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962727441301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (926844126233970400572601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136784186475 : Int) * (-136784186475 : Int) * (926844126233970400572601 : Int) = (18709913669627572925625 : Int) * 962727441301 * 962727441301 := rfl
  have hBridge6 : (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogY) = N3.frac (18709913669627572925625) (926844126233970400572601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F02LogY ^ 2) = (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogY) := pow_two q11EdgeS001G014082F02LogY
  have hBridge8 : (q11EdgeS001G014082F02LogY ^ 2) = N3.frac (18709913669627572925625) (926844126233970400572601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F02LogH2 = N3.frac (62205207806110653964574397199446940006916097828904280218976585709805427552) (306535540858731059801768141425052299185932347611512335772589073816149153385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082F02LogH3 = N3.frac (9600254177787651727889752958454747815668807624711) (66146082643749728536216815524821763516847736700477) := rfl
  have hInt19 : (926844126233970400572601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (66146082643749728536216815524821763516847736700477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61307108171746211960353628285010459837186469522302467154517814763229830677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18709913669627572925625 : Int) * (9600254177787651727889752958454747815668807624711 : Int) * (61307108171746211960353628285010459837186469522302467154517814763229830677 : Int) = (179619926872888400844153782887296033945925661320362612891754189315119375 : Int) * 926844126233970400572601 * 66146082643749728536216815524821763516847736700477 := rfl
  have hBridge23 : ((q11EdgeS001G014082F02LogY ^ 2) * q11EdgeS001G014082F02LogH3) = N3.frac (179619926872888400844153782887296033945925661320362612891754189315119375) (61307108171746211960353628285010459837186469522302467154517814763229830677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61307108171746211960353628285010459837186469522302467154517814763229830677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (306535540858731059801768141425052299185932347611512335772589073816149153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61307108171746211960353628285010459837186469522302467154517814763229830677 + (179619926872888400844153782887296033945925661320362612891754189315119375 : Int) * 5) * (306535540858731059801768141425052299185932347611512335772589073816149153385 : Int) = (62205207806110653964574397199446940006916097828904280218976585709805427552 : Int) * 5 * 61307108171746211960353628285010459837186469522302467154517814763229830677 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G014082F02LogY ^ 2) * q11EdgeS001G014082F02LogH3)) = N3.frac (62205207806110653964574397199446940006916097828904280218976585709805427552) (306535540858731059801768141425052299185932347611512335772589073816149153385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (306535540858731059801768141425052299185932347611512335772589073816149153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (306535540858731059801768141425052299185932347611512335772589073816149153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62205207806110653964574397199446940006916097828904280218976585709805427552 : Int) * 306535540858731059801768141425052299185932347611512335772589073816149153385 = (62205207806110653964574397199446940006916097828904280218976585709805427552 : Int) * 306535540858731059801768141425052299185932347611512335772589073816149153385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G014082F02LogY ^ 2) * q11EdgeS001G014082F02LogH3)) = q11EdgeS001G014082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082F02LogY ^ 2) 2 3 q11EdgeS001G014082F02LogH3 q11EdgeS001G014082F02LogH2 q11EdgeS001G014082F02LogH3_exact hBridge32
theorem q11EdgeS001G014082F02LogH1_exact : hsum (q11EdgeS001G014082F02LogY ^ 2) 1 5 = q11EdgeS001G014082F02LogH1 := by
  have hBridge1 : q11EdgeS001G014082F02LogY = N3.frac (-136784186475) (962727441301) := rfl
  have hInt2 : (962727441301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962727441301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (926844126233970400572601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136784186475 : Int) * (-136784186475 : Int) * (926844126233970400572601 : Int) = (18709913669627572925625 : Int) * 962727441301 * 962727441301 := rfl
  have hBridge6 : (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogY) = N3.frac (18709913669627572925625) (926844126233970400572601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F02LogY ^ 2) = (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogY) := pow_two q11EdgeS001G014082F02LogY
  have hBridge8 : (q11EdgeS001G014082F02LogY ^ 2) = N3.frac (18709913669627572925625) (926844126233970400572601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F02LogH1 = N3.frac (57520445546085768493450133519922412363641284950986146104832516074117727226068595429293912648572877) (170466399316120873125287839847544521443982564536019385418279493315174877820124691986010375226442631) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082F02LogH2 = N3.frac (62205207806110653964574397199446940006916097828904280218976585709805427552) (306535540858731059801768141425052299185932347611512335772589073816149153385) := rfl
  have hInt19 : (926844126233970400572601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (306535540858731059801768141425052299185932347611512335772589073816149153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56822133105373624375095946615848173814660854845339795139426497771724959273374897328670125075480877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18709913669627572925625 : Int) * (62205207806110653964574397199446940006916097828904280218976585709805427552 : Int) * (56822133105373624375095946615848173814660854845339795139426497771724959273374897328670125075480877 : Int) = (232770813570714706118062301358079516326810035215450321802006100797589317564566033541262524364000 : Int) * 926844126233970400572601 * 306535540858731059801768141425052299185932347611512335772589073816149153385 := rfl
  have hBridge23 : ((q11EdgeS001G014082F02LogY ^ 2) * q11EdgeS001G014082F02LogH2) = N3.frac (232770813570714706118062301358079516326810035215450321802006100797589317564566033541262524364000) (56822133105373624375095946615848173814660854845339795139426497771724959273374897328670125075480877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56822133105373624375095946615848173814660854845339795139426497771724959273374897328670125075480877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (170466399316120873125287839847544521443982564536019385418279493315174877820124691986010375226442631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56822133105373624375095946615848173814660854845339795139426497771724959273374897328670125075480877 + (232770813570714706118062301358079516326810035215450321802006100797589317564566033541262524364000 : Int) * 3) * (170466399316120873125287839847544521443982564536019385418279493315174877820124691986010375226442631 : Int) = (57520445546085768493450133519922412363641284950986146104832516074117727226068595429293912648572877 : Int) * 3 * 56822133105373624375095946615848173814660854845339795139426497771724959273374897328670125075480877 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G014082F02LogY ^ 2) * q11EdgeS001G014082F02LogH2)) = N3.frac (57520445546085768493450133519922412363641284950986146104832516074117727226068595429293912648572877) (170466399316120873125287839847544521443982564536019385418279493315174877820124691986010375226442631) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (170466399316120873125287839847544521443982564536019385418279493315174877820124691986010375226442631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (170466399316120873125287839847544521443982564536019385418279493315174877820124691986010375226442631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57520445546085768493450133519922412363641284950986146104832516074117727226068595429293912648572877 : Int) * 170466399316120873125287839847544521443982564536019385418279493315174877820124691986010375226442631 = (57520445546085768493450133519922412363641284950986146104832516074117727226068595429293912648572877 : Int) * 170466399316120873125287839847544521443982564536019385418279493315174877820124691986010375226442631 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G014082F02LogY ^ 2) * q11EdgeS001G014082F02LogH2)) = q11EdgeS001G014082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082F02LogY ^ 2) 1 4 q11EdgeS001G014082F02LogH2 q11EdgeS001G014082F02LogH1 q11EdgeS001G014082F02LogH2_exact hBridge32
theorem q11EdgeS001G014082F02LogH0_exact : hsum (q11EdgeS001G014082F02LogY ^ 2) 0 6 = q11EdgeS001G014082F02LogH0 := by
  have hBridge1 : q11EdgeS001G014082F02LogY = N3.frac (-136784186475) (962727441301) := rfl
  have hInt2 : (962727441301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962727441301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (926844126233970400572601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136784186475 : Int) * (-136784186475 : Int) * (926844126233970400572601 : Int) = (18709913669627572925625 : Int) * 962727441301 * 962727441301 := rfl
  have hBridge6 : (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogY) = N3.frac (18709913669627572925625) (926844126233970400572601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F02LogY ^ 2) = (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogY) := pow_two q11EdgeS001G014082F02LogY
  have hBridge8 : (q11EdgeS001G014082F02LogY ^ 2) = N3.frac (18709913669627572925625) (926844126233970400572601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F02LogH0 = N3.frac (53023994498935639552667545668941077225453414111564579753512564505091669854932267302750419861897218406137243201019530075452) (52665260308800380031442018090069449766838383690408833845975510618461452880997101246693714300736377690032635272386225651077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082F02LogH1 = N3.frac (57520445546085768493450133519922412363641284950986146104832516074117727226068595429293912648572877) (170466399316120873125287839847544521443982564536019385418279493315174877820124691986010375226442631) := rfl
  have hInt19 : (926844126233970400572601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (170466399316120873125287839847544521443982564536019385418279493315174877820124691986010375226442631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52665260308800380031442018090069449766838383690408833845975510618461452880997101246693714300736377690032635272386225651077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18709913669627572925625 : Int) * (57520445546085768493450133519922412363641284950986146104832516074117727226068595429293912648572877 : Int) * (52665260308800380031442018090069449766838383690408833845975510618461452880997101246693714300736377690032635272386225651077 : Int) = (358734190135259521225527578871627458615030421155745907537053886630216973935166056056705561160840716104607928633304424375 : Int) * 926844126233970400572601 * 170466399316120873125287839847544521443982564536019385418279493315174877820124691986010375226442631 := rfl
  have hBridge23 : ((q11EdgeS001G014082F02LogY ^ 2) * q11EdgeS001G014082F02LogH1) = N3.frac (358734190135259521225527578871627458615030421155745907537053886630216973935166056056705561160840716104607928633304424375) (52665260308800380031442018090069449766838383690408833845975510618461452880997101246693714300736377690032635272386225651077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52665260308800380031442018090069449766838383690408833845975510618461452880997101246693714300736377690032635272386225651077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52665260308800380031442018090069449766838383690408833845975510618461452880997101246693714300736377690032635272386225651077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52665260308800380031442018090069449766838383690408833845975510618461452880997101246693714300736377690032635272386225651077 + (358734190135259521225527578871627458615030421155745907537053886630216973935166056056705561160840716104607928633304424375 : Int) * 1) * (52665260308800380031442018090069449766838383690408833845975510618461452880997101246693714300736377690032635272386225651077 : Int) = (53023994498935639552667545668941077225453414111564579753512564505091669854932267302750419861897218406137243201019530075452 : Int) * 1 * 52665260308800380031442018090069449766838383690408833845975510618461452880997101246693714300736377690032635272386225651077 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G014082F02LogY ^ 2) * q11EdgeS001G014082F02LogH1)) = N3.frac (53023994498935639552667545668941077225453414111564579753512564505091669854932267302750419861897218406137243201019530075452) (52665260308800380031442018090069449766838383690408833845975510618461452880997101246693714300736377690032635272386225651077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52665260308800380031442018090069449766838383690408833845975510618461452880997101246693714300736377690032635272386225651077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52665260308800380031442018090069449766838383690408833845975510618461452880997101246693714300736377690032635272386225651077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53023994498935639552667545668941077225453414111564579753512564505091669854932267302750419861897218406137243201019530075452 : Int) * 52665260308800380031442018090069449766838383690408833845975510618461452880997101246693714300736377690032635272386225651077 = (53023994498935639552667545668941077225453414111564579753512564505091669854932267302750419861897218406137243201019530075452 : Int) * 52665260308800380031442018090069449766838383690408833845975510618461452880997101246693714300736377690032635272386225651077 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G014082F02LogY ^ 2) * q11EdgeS001G014082F02LogH1)) = q11EdgeS001G014082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082F02LogY ^ 2) 0 5 q11EdgeS001G014082F02LogH1 q11EdgeS001G014082F02LogH0 q11EdgeS001G014082F02LogH1_exact hBridge32
theorem q11EdgeS001G014082F02LogP0_exact : (q11EdgeS001G014082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G014082F02LogP0 := by
  have hBridge1 : q11EdgeS001G014082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G014082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G014082F02LogP1_exact : (q11EdgeS001G014082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G014082F02LogP1 := by
  have hBridge1 : q11EdgeS001G014082F02LogP1 = N3.frac (18709913669627572925625) (926844126233970400572601) := rfl
  have hBridge2 : q11EdgeS001G014082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G014082F02LogY = N3.frac (-136784186475) (962727441301) := rfl
  have hInt4 : (962727441301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962727441301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (926844126233970400572601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136784186475 : Int) * (-136784186475 : Int) * (926844126233970400572601 : Int) = (18709913669627572925625 : Int) * 962727441301 * 962727441301 := rfl
  have hBridge8 : (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogY) = N3.frac (18709913669627572925625) (926844126233970400572601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F02LogY ^ 2) = (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogY) := pow_two q11EdgeS001G014082F02LogY
  have hBridge10 : (q11EdgeS001G014082F02LogY ^ 2) = N3.frac (18709913669627572925625) (926844126233970400572601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (926844126233970400572601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (926844126233970400572601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (18709913669627572925625 : Int) * (926844126233970400572601 : Int) = (18709913669627572925625 : Int) * 1 * 926844126233970400572601 := rfl
  have hBridge15 : (q11EdgeS001G014082F02LogP0 * (q11EdgeS001G014082F02LogY ^ 2)) = N3.frac (18709913669627572925625) (926844126233970400572601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (926844126233970400572601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (926844126233970400572601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18709913669627572925625 : Int) * 926844126233970400572601 = (18709913669627572925625 : Int) * 926844126233970400572601 := rfl
  have hBridge19 : (q11EdgeS001G014082F02LogP0 * (q11EdgeS001G014082F02LogY ^ 2)) = q11EdgeS001G014082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F02LogY ^ 2) 0 q11EdgeS001G014082F02LogP0 q11EdgeS001G014082F02LogP1 q11EdgeS001G014082F02LogP0_exact hBridge19
theorem q11EdgeS001G014082F02LogP2_exact : (q11EdgeS001G014082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G014082F02LogP2 := by
  have hBridge1 : q11EdgeS001G014082F02LogP2 = N3.frac (350060869524916712080284863513227521781640625) (859040034334412058911906695127555370348671905201) := rfl
  have hBridge2 : q11EdgeS001G014082F02LogP1 = N3.frac (18709913669627572925625) (926844126233970400572601) := rfl
  have hBridge3 : q11EdgeS001G014082F02LogY = N3.frac (-136784186475) (962727441301) := rfl
  have hInt4 : (962727441301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962727441301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (926844126233970400572601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136784186475 : Int) * (-136784186475 : Int) * (926844126233970400572601 : Int) = (18709913669627572925625 : Int) * 962727441301 * 962727441301 := rfl
  have hBridge8 : (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogY) = N3.frac (18709913669627572925625) (926844126233970400572601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F02LogY ^ 2) = (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogY) := pow_two q11EdgeS001G014082F02LogY
  have hBridge10 : (q11EdgeS001G014082F02LogY ^ 2) = N3.frac (18709913669627572925625) (926844126233970400572601) := hBridge9.trans hBridge8
  have hInt11 : (926844126233970400572601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (926844126233970400572601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (859040034334412058911906695127555370348671905201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18709913669627572925625 : Int) * (18709913669627572925625 : Int) * (859040034334412058911906695127555370348671905201 : Int) = (350060869524916712080284863513227521781640625 : Int) * 926844126233970400572601 * 926844126233970400572601 := rfl
  have hBridge15 : (q11EdgeS001G014082F02LogP1 * (q11EdgeS001G014082F02LogY ^ 2)) = N3.frac (350060869524916712080284863513227521781640625) (859040034334412058911906695127555370348671905201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (859040034334412058911906695127555370348671905201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (859040034334412058911906695127555370348671905201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (350060869524916712080284863513227521781640625 : Int) * 859040034334412058911906695127555370348671905201 = (350060869524916712080284863513227521781640625 : Int) * 859040034334412058911906695127555370348671905201 := rfl
  have hBridge19 : (q11EdgeS001G014082F02LogP1 * (q11EdgeS001G014082F02LogY ^ 2)) = q11EdgeS001G014082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F02LogY ^ 2) 1 q11EdgeS001G014082F02LogP1 q11EdgeS001G014082F02LogP2 q11EdgeS001G014082F02LogP1_exact hBridge19
theorem q11EdgeS001G014082F02LogP3_exact : (q11EdgeS001G014082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G014082F02LogP3 := by
  have hBridge1 : q11EdgeS001G014082F02LogP3 = N3.frac (6549608647925953451472042578094615123767713174663975744443603515625) (796196210022678077407189977727408569314109993796135937071659931989997801) := rfl
  have hBridge2 : q11EdgeS001G014082F02LogP2 = N3.frac (350060869524916712080284863513227521781640625) (859040034334412058911906695127555370348671905201) := rfl
  have hBridge3 : q11EdgeS001G014082F02LogY = N3.frac (-136784186475) (962727441301) := rfl
  have hInt4 : (962727441301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962727441301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (926844126233970400572601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136784186475 : Int) * (-136784186475 : Int) * (926844126233970400572601 : Int) = (18709913669627572925625 : Int) * 962727441301 * 962727441301 := rfl
  have hBridge8 : (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogY) = N3.frac (18709913669627572925625) (926844126233970400572601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F02LogY ^ 2) = (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogY) := pow_two q11EdgeS001G014082F02LogY
  have hBridge10 : (q11EdgeS001G014082F02LogY ^ 2) = N3.frac (18709913669627572925625) (926844126233970400572601) := hBridge9.trans hBridge8
  have hInt11 : (859040034334412058911906695127555370348671905201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (926844126233970400572601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (796196210022678077407189977727408569314109993796135937071659931989997801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (350060869524916712080284863513227521781640625 : Int) * (18709913669627572925625 : Int) * (796196210022678077407189977727408569314109993796135937071659931989997801 : Int) = (6549608647925953451472042578094615123767713174663975744443603515625 : Int) * 859040034334412058911906695127555370348671905201 * 926844126233970400572601 := rfl
  have hBridge15 : (q11EdgeS001G014082F02LogP2 * (q11EdgeS001G014082F02LogY ^ 2)) = N3.frac (6549608647925953451472042578094615123767713174663975744443603515625) (796196210022678077407189977727408569314109993796135937071659931989997801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (796196210022678077407189977727408569314109993796135937071659931989997801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (796196210022678077407189977727408569314109993796135937071659931989997801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6549608647925953451472042578094615123767713174663975744443603515625 : Int) * 796196210022678077407189977727408569314109993796135937071659931989997801 = (6549608647925953451472042578094615123767713174663975744443603515625 : Int) * 796196210022678077407189977727408569314109993796135937071659931989997801 := rfl
  have hBridge19 : (q11EdgeS001G014082F02LogP2 * (q11EdgeS001G014082F02LogY ^ 2)) = q11EdgeS001G014082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F02LogY ^ 2) 2 q11EdgeS001G014082F02LogP2 q11EdgeS001G014082F02LogP3 q11EdgeS001G014082F02LogP2_exact hBridge19
theorem q11EdgeS001G014082F02LogP4_exact : (q11EdgeS001G014082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G014082F02LogP4 := by
  have hBridge1 : q11EdgeS001G014082F02LogP4 = N3.frac (122542612372540762042432188799150315703105068658798179492789556100843152174243316650390625) (737949780589267849027220085920106153437153959030386949862681789243181289264609056216495130850401) := rfl
  have hBridge2 : q11EdgeS001G014082F02LogP3 = N3.frac (6549608647925953451472042578094615123767713174663975744443603515625) (796196210022678077407189977727408569314109993796135937071659931989997801) := rfl
  have hBridge3 : q11EdgeS001G014082F02LogY = N3.frac (-136784186475) (962727441301) := rfl
  have hInt4 : (962727441301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962727441301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (926844126233970400572601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136784186475 : Int) * (-136784186475 : Int) * (926844126233970400572601 : Int) = (18709913669627572925625 : Int) * 962727441301 * 962727441301 := rfl
  have hBridge8 : (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogY) = N3.frac (18709913669627572925625) (926844126233970400572601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F02LogY ^ 2) = (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogY) := pow_two q11EdgeS001G014082F02LogY
  have hBridge10 : (q11EdgeS001G014082F02LogY ^ 2) = N3.frac (18709913669627572925625) (926844126233970400572601) := hBridge9.trans hBridge8
  have hInt11 : (796196210022678077407189977727408569314109993796135937071659931989997801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (926844126233970400572601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (737949780589267849027220085920106153437153959030386949862681789243181289264609056216495130850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6549608647925953451472042578094615123767713174663975744443603515625 : Int) * (18709913669627572925625 : Int) * (737949780589267849027220085920106153437153959030386949862681789243181289264609056216495130850401 : Int) = (122542612372540762042432188799150315703105068658798179492789556100843152174243316650390625 : Int) * 796196210022678077407189977727408569314109993796135937071659931989997801 * 926844126233970400572601 := rfl
  have hBridge15 : (q11EdgeS001G014082F02LogP3 * (q11EdgeS001G014082F02LogY ^ 2)) = N3.frac (122542612372540762042432188799150315703105068658798179492789556100843152174243316650390625) (737949780589267849027220085920106153437153959030386949862681789243181289264609056216495130850401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (737949780589267849027220085920106153437153959030386949862681789243181289264609056216495130850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (737949780589267849027220085920106153437153959030386949862681789243181289264609056216495130850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (122542612372540762042432188799150315703105068658798179492789556100843152174243316650390625 : Int) * 737949780589267849027220085920106153437153959030386949862681789243181289264609056216495130850401 = (122542612372540762042432188799150315703105068658798179492789556100843152174243316650390625 : Int) * 737949780589267849027220085920106153437153959030386949862681789243181289264609056216495130850401 := rfl
  have hBridge19 : (q11EdgeS001G014082F02LogP3 * (q11EdgeS001G014082F02LogY ^ 2)) = q11EdgeS001G014082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F02LogY ^ 2) 3 q11EdgeS001G014082F02LogP3 q11EdgeS001G014082F02LogP4 q11EdgeS001G014082F02LogP3_exact hBridge19
theorem q11EdgeS001G014082F02LogP5_exact : (q11EdgeS001G014082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G014082F02LogP5 := by
  have hBridge1 : q11EdgeS001G014082F02LogP5 = N3.frac (2292761698340873349757744095668347306474545988982371582439427271032321455604573304468275806877842044830322265625) (683964419594810130278467767403499347621277710265049790207474163876122764688274042164853432477095814156267990550470463001) := rfl
  have hBridge2 : q11EdgeS001G014082F02LogP4 = N3.frac (122542612372540762042432188799150315703105068658798179492789556100843152174243316650390625) (737949780589267849027220085920106153437153959030386949862681789243181289264609056216495130850401) := rfl
  have hBridge3 : q11EdgeS001G014082F02LogY = N3.frac (-136784186475) (962727441301) := rfl
  have hInt4 : (962727441301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962727441301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (926844126233970400572601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136784186475 : Int) * (-136784186475 : Int) * (926844126233970400572601 : Int) = (18709913669627572925625 : Int) * 962727441301 * 962727441301 := rfl
  have hBridge8 : (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogY) = N3.frac (18709913669627572925625) (926844126233970400572601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F02LogY ^ 2) = (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogY) := pow_two q11EdgeS001G014082F02LogY
  have hBridge10 : (q11EdgeS001G014082F02LogY ^ 2) = N3.frac (18709913669627572925625) (926844126233970400572601) := hBridge9.trans hBridge8
  have hInt11 : (737949780589267849027220085920106153437153959030386949862681789243181289264609056216495130850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (926844126233970400572601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (683964419594810130278467767403499347621277710265049790207474163876122764688274042164853432477095814156267990550470463001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (122542612372540762042432188799150315703105068658798179492789556100843152174243316650390625 : Int) * (18709913669627572925625 : Int) * (683964419594810130278467767403499347621277710265049790207474163876122764688274042164853432477095814156267990550470463001 : Int) = (2292761698340873349757744095668347306474545988982371582439427271032321455604573304468275806877842044830322265625 : Int) * 737949780589267849027220085920106153437153959030386949862681789243181289264609056216495130850401 * 926844126233970400572601 := rfl
  have hBridge15 : (q11EdgeS001G014082F02LogP4 * (q11EdgeS001G014082F02LogY ^ 2)) = N3.frac (2292761698340873349757744095668347306474545988982371582439427271032321455604573304468275806877842044830322265625) (683964419594810130278467767403499347621277710265049790207474163876122764688274042164853432477095814156267990550470463001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (683964419594810130278467767403499347621277710265049790207474163876122764688274042164853432477095814156267990550470463001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (683964419594810130278467767403499347621277710265049790207474163876122764688274042164853432477095814156267990550470463001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2292761698340873349757744095668347306474545988982371582439427271032321455604573304468275806877842044830322265625 : Int) * 683964419594810130278467767403499347621277710265049790207474163876122764688274042164853432477095814156267990550470463001 = (2292761698340873349757744095668347306474545988982371582439427271032321455604573304468275806877842044830322265625 : Int) * 683964419594810130278467767403499347621277710265049790207474163876122764688274042164853432477095814156267990550470463001 := rfl
  have hBridge19 : (q11EdgeS001G014082F02LogP4 * (q11EdgeS001G014082F02LogY ^ 2)) = q11EdgeS001G014082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F02LogY ^ 2) 4 q11EdgeS001G014082F02LogP4 q11EdgeS001G014082F02LogP5 q11EdgeS001G014082F02LogP4_exact hBridge19
theorem q11EdgeS001G014082F02LogP6_exact : (q11EdgeS001G014082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G014082F02LogP6 := by
  have hBridge1 : q11EdgeS001G014082F02LogP6 = N3.frac (42897373440986436074818959690774316307166094808663216801219876613361371189849146518012712917780670820915492172353034079074859619140625) (633928404854476498563896869227980732521697944219591825480418793695582364140558924471623851680531913245600971889812279706960184199719107984835601) := rfl
  have hBridge2 : q11EdgeS001G014082F02LogP5 = N3.frac (2292761698340873349757744095668347306474545988982371582439427271032321455604573304468275806877842044830322265625) (683964419594810130278467767403499347621277710265049790207474163876122764688274042164853432477095814156267990550470463001) := rfl
  have hBridge3 : q11EdgeS001G014082F02LogY = N3.frac (-136784186475) (962727441301) := rfl
  have hInt4 : (962727441301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962727441301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (926844126233970400572601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136784186475 : Int) * (-136784186475 : Int) * (926844126233970400572601 : Int) = (18709913669627572925625 : Int) * 962727441301 * 962727441301 := rfl
  have hBridge8 : (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogY) = N3.frac (18709913669627572925625) (926844126233970400572601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F02LogY ^ 2) = (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogY) := pow_two q11EdgeS001G014082F02LogY
  have hBridge10 : (q11EdgeS001G014082F02LogY ^ 2) = N3.frac (18709913669627572925625) (926844126233970400572601) := hBridge9.trans hBridge8
  have hInt11 : (683964419594810130278467767403499347621277710265049790207474163876122764688274042164853432477095814156267990550470463001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (926844126233970400572601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (633928404854476498563896869227980732521697944219591825480418793695582364140558924471623851680531913245600971889812279706960184199719107984835601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2292761698340873349757744095668347306474545988982371582439427271032321455604573304468275806877842044830322265625 : Int) * (18709913669627572925625 : Int) * (633928404854476498563896869227980732521697944219591825480418793695582364140558924471623851680531913245600971889812279706960184199719107984835601 : Int) = (42897373440986436074818959690774316307166094808663216801219876613361371189849146518012712917780670820915492172353034079074859619140625 : Int) * 683964419594810130278467767403499347621277710265049790207474163876122764688274042164853432477095814156267990550470463001 * 926844126233970400572601 := rfl
  have hBridge15 : (q11EdgeS001G014082F02LogP5 * (q11EdgeS001G014082F02LogY ^ 2)) = N3.frac (42897373440986436074818959690774316307166094808663216801219876613361371189849146518012712917780670820915492172353034079074859619140625) (633928404854476498563896869227980732521697944219591825480418793695582364140558924471623851680531913245600971889812279706960184199719107984835601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (633928404854476498563896869227980732521697944219591825480418793695582364140558924471623851680531913245600971889812279706960184199719107984835601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (633928404854476498563896869227980732521697944219591825480418793695582364140558924471623851680531913245600971889812279706960184199719107984835601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42897373440986436074818959690774316307166094808663216801219876613361371189849146518012712917780670820915492172353034079074859619140625 : Int) * 633928404854476498563896869227980732521697944219591825480418793695582364140558924471623851680531913245600971889812279706960184199719107984835601 = (42897373440986436074818959690774316307166094808663216801219876613361371189849146518012712917780670820915492172353034079074859619140625 : Int) * 633928404854476498563896869227980732521697944219591825480418793695582364140558924471623851680531913245600971889812279706960184199719107984835601 := rfl
  have hBridge19 : (q11EdgeS001G014082F02LogP5 * (q11EdgeS001G014082F02LogY ^ 2)) = q11EdgeS001G014082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F02LogY ^ 2) 5 q11EdgeS001G014082F02LogP5 q11EdgeS001G014082F02LogP6 q11EdgeS001G014082F02LogP5_exact hBridge19
def q11EdgeS001G014082F02LogPositive : QI := ⟨((218503237535 : Rat) / 68719476736), ((3496051800605 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G014082F02LogPositive_exact : logPos q11EdgeS001G014082F02LogArgument q11EdgeS001G014082F02LogK = q11EdgeS001G014082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G014082F02LogArgument q11EdgeS001G014082F02LogK q11EdgeS001G014082F02LogDown q11EdgeS001G014082F02LogUp q11EdgeS001G014082F02LogY q11EdgeS001G014082F02LogH0 q11EdgeS001G014082F02LogP6 q11EdgeS001G014082F02LogPositive
    q11EdgeS001G014082F02LogDown_exact q11EdgeS001G014082F02LogUp_exact q11EdgeS001G014082F02LogY_exact q11EdgeS001G014082F02LogH0_exact q11EdgeS001G014082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082F02LogDown = N3.frac (412971627413) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G014082F02LogUp = N3.frac (825943254827) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G014082F02LogY = N3.frac (-136784186475) (962727441301) := rfl
  have hBridge7 : q11EdgeS001G014082F02LogH0 = N3.frac (53023994498935639552667545668941077225453414111564579753512564505091669854932267302750419861897218406137243201019530075452) (52665260308800380031442018090069449766838383690408833845975510618461452880997101246693714300736377690032635272386225651077) := rfl
  have hBridge8 : q11EdgeS001G014082F02LogP6 = N3.frac (42897373440986436074818959690774316307166094808663216801219876613361371189849146518012712917780670820915492172353034079074859619140625) (633928404854476498563896869227980732521697944219591825480418793695582364140558924471623851680531913245600971889812279706960184199719107984835601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (412971627413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 412971627412 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G014082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (962727441301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 962727441300 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-136784186475 : Int) * 1 < (0 : Int) * 962727441301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136784186474 rfl
  have hBridge16 : q11EdgeS001G014082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G014082F02LogY) = N3.frac (136784186475) (962727441301) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-136784186475) (962727441301))
  have hInt18 : (962727441301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52665260308800380031442018090069449766838383690408833845975510618461452880997101246693714300736377690032635272386225651077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50702291302542503000446588005192316331417268170661786343143250474018350585421314128827476754787845313656259846970552201698173024931177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-136784186475 : Int) * (53023994498935639552667545668941077225453414111564579753512564505091669854932267302750419861897218406137243201019530075452 : Int) * (50702291302542503000446588005192316331417268170661786343143250474018350585421314128827476754787845313656259846970552201698173024931177 : Int) = (-7252843951191786709595463150461014922993795412261645931009472159519925056406191449233958710774292869748878958450681311957497187911700 : Int) * 962727441301 * 52665260308800380031442018090069449766838383690408833845975510618461452880997101246693714300736377690032635272386225651077 := rfl
  have hBridge22 : (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogH0) = N3.frac (-7252843951191786709595463150461014922993795412261645931009472159519925056406191449233958710774292869748878958450681311957497187911700) (50702291302542503000446588005192316331417268170661786343143250474018350585421314128827476754787845313656259846970552201698173024931177) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (50702291302542503000446588005192316331417268170661786343143250474018350585421314128827476754787845313656259846970552201698173024931177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50702291302542503000446588005192316331417268170661786343143250474018350585421314128827476754787845313656259846970552201698173024931177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7252843951191786709595463150461014922993795412261645931009472159519925056406191449233958710774292869748878958450681311957497187911700 : Int) * (50702291302542503000446588005192316331417268170661786343143250474018350585421314128827476754787845313656259846970552201698173024931177 : Int) = (-14505687902383573419190926300922029845987590824523291862018944319039850112812382898467917421548585739497757916901362623914994375823400 : Int) * 1 * 50702291302542503000446588005192316331417268170661786343143250474018350585421314128827476754787845313656259846970552201698173024931177 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogH0)) = N3.frac (-14505687902383573419190926300922029845987590824523291862018944319039850112812382898467917421548585739497757916901362623914994375823400) (50702291302542503000446588005192316331417268170661786343143250474018350585421314128827476754787845313656259846970552201698173024931177) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (962727441301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (633928404854476498563896869227980732521697944219591825480418793695582364140558924471623851680531913245600971889812279706960184199719107984835601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (610300271173574586718258033967498493855541939302519461419379320332460999336140749272586944108920817713611534061517802551491504215279225193158896459862556901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136784186475 : Int) * (42897373440986436074818959690774316307166094808663216801219876613361371189849146518012712917780670820915492172353034079074859619140625 : Int) * (610300271173574586718258033967498493855541939302519461419379320332460999336140749272586944108920817713611534061517802551491504215279225193158896459862556901 : Int) = (5867682328039601080003703634208382418900040491105718892411412610158513273394018284439447870166352620718696011519540253004205493628978729248046875 : Int) * 962727441301 * 633928404854476498563896869227980732521697944219591825480418793695582364140558924471623851680531913245600971889812279706960184199719107984835601 := rfl
  have hBridge32 : ((-q11EdgeS001G014082F02LogY) * q11EdgeS001G014082F02LogP6) = N3.frac (5867682328039601080003703634208382418900040491105718892411412610158513273394018284439447870166352620718696011519540253004205493628978729248046875) (610300271173574586718258033967498493855541939302519461419379320332460999336140749272586944108920817713611534061517802551491504215279225193158896459862556901) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (962727441301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (962727441301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (926844126233970400572601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-136784186475 : Int) * (-136784186475 : Int) * (926844126233970400572601 : Int) = (18709913669627572925625 : Int) * 962727441301 * 962727441301 := rfl
  have hBridge37 : (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogY) = N3.frac (18709913669627572925625) (926844126233970400572601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G014082F02LogY ^ 2) = (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogY) := pow_two q11EdgeS001G014082F02LogY
  have hBridge39 : (q11EdgeS001G014082F02LogY ^ 2) = N3.frac (18709913669627572925625) (926844126233970400572601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (926844126233970400572601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (926844126233970400572601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 926844126233970400572601 - (18709913669627572925625 : Int) * 1) * (926844126233970400572601 : Int) = (908134212564342827646976 : Int) * 1 * 926844126233970400572601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G014082F02LogY ^ 2)) = N3.frac (908134212564342827646976) (926844126233970400572601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (610300271173574586718258033967498493855541939302519461419379320332460999336140749272586944108920817713611534061517802551491504215279225193158896459862556901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (926844126233970400572601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (597980329704446285723061193439814600761789686646158661638002166624452145481160745874278868526346203740015121888947265049715020881124310727249390903834443776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (908134212564342827646976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5867682328039601080003703634208382418900040491105718892411412610158513273394018284439447870166352620718696011519540253004205493628978729248046875 : Int) * 926844126233970400572601 * (597980329704446285723061193439814600761789686646158661638002166624452145481160745874278868526346203740015121888947265049715020881124310727249390903834443776 : Int) = (5867682328039601080003703634208382418900040491105718892411412610158513273394018284439447870166352620718696011519540253004205493628978729248046875 : Int) * 610300271173574586718258033967498493855541939302519461419379320332460999336140749272586944108920817713611534061517802551491504215279225193158896459862556901 * (908134212564342827646976 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G014082F02LogY) * q11EdgeS001G014082F02LogP6) / ((1 : Rat) - (q11EdgeS001G014082F02LogY ^ 2))) = N3.frac (5867682328039601080003703634208382418900040491105718892411412610158513273394018284439447870166352620718696011519540253004205493628978729248046875) (597980329704446285723061193439814600761789686646158661638002166624452145481160745874278868526346203740015121888947265049715020881124310727249390903834443776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (597980329704446285723061193439814600761789686646158661638002166624452145481160745874278868526346203740015121888947265049715020881124310727249390903834443776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (298990164852223142861530596719907300380894843323079330819001083312226072740580372937139434263173101870007560944473632524857510440562155363624695451917221888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5867682328039601080003703634208382418900040491105718892411412610158513273394018284439447870166352620718696011519540253004205493628978729248046875 : Int) * (298990164852223142861530596719907300380894843323079330819001083312226072740580372937139434263173101870007560944473632524857510440562155363624695451917221888 : Int) = (5867682328039601080003703634208382418900040491105718892411412610158513273394018284439447870166352620718696011519540253004205493628978729248046875 : Int) * 1 * 597980329704446285723061193439814600761789686646158661638002166624452145481160745874278868526346203740015121888947265049715020881124310727249390903834443776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G014082F02LogY) * q11EdgeS001G014082F02LogP6) / ((1 : Rat) - (q11EdgeS001G014082F02LogY ^ 2)))) = N3.frac (5867682328039601080003703634208382418900040491105718892411412610158513273394018284439447870166352620718696011519540253004205493628978729248046875) (298990164852223142861530596719907300380894843323079330819001083312226072740580372937139434263173101870007560944473632524857510440562155363624695451917221888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G014082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G014082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G014082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G014082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((825943254827 : Int) * 549755813888 - (412971627413 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G014082F02LogUp - q11EdgeS001G014082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (825943254826 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (412971627413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (825943254826 : Int) = (1 : Int) * 1099511627776 * (412971627413 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G014082F02LogUp - q11EdgeS001G014082F02LogDown) / q11EdgeS001G014082F02LogDown) = N3.frac (1) (825943254826) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (50702291302542503000446588005192316331417268170661786343143250474018350585421314128827476754787845313656259846970552201698173024931177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (298990164852223142861530596719907300380894843323079330819001083312226072740580372937139434263173101870007560944473632524857510440562155363624695451917221888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (23022242693621182000337855947432862129328902935877108473063083415041407601024688716159736438264328843990582192724469704414028303923285962999101549797626085376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14505687902383573419190926300922029845987590824523291862018944319039850112812382898467917421548585739497757916901362623914994375823400 : Int) * 298990164852223142861530596719907300380894843323079330819001083312226072740580372937139434263173101870007560944473632524857510440562155363624695451917221888 - (5867682328039601080003703634208382418900040491105718892411412610158513273394018284439447870166352620718696011519540253004205493628978729248046875 : Int) * 50702291302542503000446588005192316331417268170661786343143250474018350585421314128827476754787845313656259846970552201698173024931177) * (23022242693621182000337855947432862129328902935877108473063083415041407601024688716159736438264328843990582192724469704414028303923285962999101549797626085376 : Int) = (-6586555730919421687547436949119625502579986406022919480429635227859567330522751474760526081408757213428655450513263842176176230406482287445484067174359628575 : Int) * 50702291302542503000446588005192316331417268170661786343143250474018350585421314128827476754787845313656259846970552201698173024931177 * 298990164852223142861530596719907300380894843323079330819001083312226072740580372937139434263173101870007560944473632524857510440562155363624695451917221888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082F02LogY) * q11EdgeS001G014082F02LogP6) / ((1 : Rat) - (q11EdgeS001G014082F02LogY ^ 2))))) = N3.frac (-6586555730919421687547436949119625502579986406022919480429635227859567330522751474760526081408757213428655450513263842176176230406482287445484067174359628575) (23022242693621182000337855947432862129328902935877108473063083415041407601024688716159736438264328843990582192724469704414028303923285962999101549797626085376) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G014082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (23022242693621182000337855947432862129328902935877108473063083415041407601024688716159736438264328843990582192724469704414028303923285962999101549797626085376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2195572156297796440156732172721182072575464528644286010080631581787243614294499274841283458544190296553667277595946283761408644096687885570440440158617600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6586555730919421687547436949119625502579986406022919480429635227859567330522751474760526081408757213428655450513263842176176230406482287445484067174359628575 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 23022242693621182000337855947432862129328902935877108473063083415041407601024688716159736438264328843990582192724469704414028303923285962999101549797626085376) * (2195572156297796440156732172721182072575464528644286010080631581787243614294499274841283458544190296553667277595946283761408644096687885570440440158617600000000000000000000 : Int) = (6981130345853061086103647611021920810118100525442756983548508834793752884088382630374346511302272938747448938524567790562560815853437306124226971589988182378887945074050321 : Int) * 23022242693621182000337855947432862129328902935877108473063083415041407601024688716159736438264328843990582192724469704414028303923285962999101549797626085376 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082F02LogY) * q11EdgeS001G014082F02LogP6) / ((1 : Rat) - (q11EdgeS001G014082F02LogY ^ 2))))) + ((q11EdgeS001G014082F02LogK : Rat) * L2.lo)) = N3.frac (6981130345853061086103647611021920810118100525442756983548508834793752884088382630374346511302272938747448938524567790562560815853437306124226971589988182378887945074050321) (2195572156297796440156732172721182072575464528644286010080631581787243614294499274841283458544190296553667277595946283761408644096687885570440440158617600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (50702291302542503000446588005192316331417268170661786343143250474018350585421314128827476754787845313656259846970552201698173024931177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (298990164852223142861530596719907300380894843323079330819001083312226072740580372937139434263173101870007560944473632524857510440562155363624695451917221888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (23022242693621182000337855947432862129328902935877108473063083415041407601024688716159736438264328843990582192724469704414028303923285962999101549797626085376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14505687902383573419190926300922029845987590824523291862018944319039850112812382898467917421548585739497757916901362623914994375823400 : Int) * 298990164852223142861530596719907300380894843323079330819001083312226072740580372937139434263173101870007560944473632524857510440562155363624695451917221888 + (5867682328039601080003703634208382418900040491105718892411412610158513273394018284439447870166352620718696011519540253004205493628978729248046875 : Int) * 50702291302542503000446588005192316331417268170661786343143250474018350585421314128827476754787845313656259846970552201698173024931177) * (23022242693621182000337855947432862129328902935877108473063083415041407601024688716159736438264328843990582192724469704414028303923285962999101549797626085376 : Int) = (-6586555730015798609029338382799055142911895513512313244799354518428209788558340430657847265605082241423037146922584656402167031443834641426621342870160409825 : Int) * 50702291302542503000446588005192316331417268170661786343143250474018350585421314128827476754787845313656259846970552201698173024931177 * 298990164852223142861530596719907300380894843323079330819001083312226072740580372937139434263173101870007560944473632524857510440562155363624695451917221888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082F02LogY) * q11EdgeS001G014082F02LogP6) / ((1 : Rat) - (q11EdgeS001G014082F02LogY ^ 2))))) = N3.frac (-6586555730015798609029338382799055142911895513512313244799354518428209788558340430657847265605082241423037146922584656402167031443834641426621342870160409825) (23022242693621182000337855947432862129328902935877108473063083415041407601024688716159736438264328843990582192724469704414028303923285962999101549797626085376) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (23022242693621182000337855947432862129328902935877108473063083415041407601024688716159736438264328843990582192724469704414028303923285962999101549797626085376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (825943254826 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (23022242693621182000337855947432862129328902935877108473063083415041407601024688716159736438264328843990582192724469704414028303923285962999101549797626085376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6586555730015798609029338382799055142911895513512313244799354518428209788558340430657847265605082241423037146922584656402167031443834641426621342870160409825 : Int) * 825943254826 + (1 : Int) * 23022242693621182000337855947432862129328902935877108473063083415041407601024688716159736438264328843990582192724469704414028303923285962999101549797626085376) * (23022242693621182000337855947432862129328902935877108473063083415041407601024688716159736438264328843990582192724469704414028303923285962999101549797626085376 : Int) = (-6586555729987924729608322665418331946895628393277570990191654791193555107645822630533911649788806178256571354021405712628929721187021271979577656743339623649 : Int) * 23022242693621182000337855947432862129328902935877108473063083415041407601024688716159736438264328843990582192724469704414028303923285962999101549797626085376 * 825943254826 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082F02LogY) * q11EdgeS001G014082F02LogP6) / ((1 : Rat) - (q11EdgeS001G014082F02LogY ^ 2))))) + ((q11EdgeS001G014082F02LogUp - q11EdgeS001G014082F02LogDown) / q11EdgeS001G014082F02LogDown)) = N3.frac (-6586555729987924729608322665418331946895628393277570990191654791193555107645822630533911649788806178256571354021405712628929721187021271979577656743339623649) (23022242693621182000337855947432862129328902935877108473063083415041407601024688716159736438264328843990582192724469704414028303923285962999101549797626085376) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G014082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (23022242693621182000337855947432862129328902935877108473063083415041407601024688716159736438264328843990582192724469704414028303923285962999101549797626085376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2195572156297796440156732172721182072575464528644286010080631581787243614294499274841283458544190296553667277595946283761408644096687885570440440158617600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6586555729987924729608322665418331946895628393277570990191654791193555107645822630533911649788806178256571354021405712628929721187021271979577656743339623649 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 23022242693621182000337855947432862129328902935877108473063083415041407601024688716159736438264328843990582192724469704414028303923285962999101549797626085376) * (2195572156297796440156732172721182072575464528644286010080631581787243614294499274841283458544190296553667277595946283761408644096687885570440440158617600000000000000000000 : Int) = (6981130345941895558574334094135152418097498040976443888540099806868776322088322001607506670377540203948338790922789738591811859190599644761385990292555896568512303036562159 : Int) * 23022242693621182000337855947432862129328902935877108473063083415041407601024688716159736438264328843990582192724469704414028303923285962999101549797626085376 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082F02LogY) * q11EdgeS001G014082F02LogP6) / ((1 : Rat) - (q11EdgeS001G014082F02LogY ^ 2))))) + ((q11EdgeS001G014082F02LogUp - q11EdgeS001G014082F02LogDown) / q11EdgeS001G014082F02LogDown)) + ((q11EdgeS001G014082F02LogK : Rat) * L2.hi)) = N3.frac (6981130345941895558574334094135152418097498040976443888540099806868776322088322001607506670377540203948338790922789738591811859190599644761385990292555896568512303036562159) (2195572156297796440156732172721182072575464528644286010080631581787243614294499274841283458544190296553667277595946283761408644096687885570440440158617600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2195572156297796440156732172721182072575464528644286010080631581787243614294499274841283458544190296553667277595946283761408644096687885570440440158617600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3496051800560 : Int) * 2195572156297796440156732172721182072575464528644286010080631581787243614294499274841283458544190296553667277595946283761408644096687885570440440158617600000000000000000000 ≤ (6981130345853061086103647611021920810118100525442756983548508834793752884088382630374346511302272938747448938524567790562560815853437306124226971589988182378887945074050321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016057923882277198236329072075957685498832792602249312302358226265891861538929409468297857113876454129533667187713765833542020535667673816820791508788465072749300045316096 rfl
  have hInt115 : (6981130345853061086103647611021920810118100525442756983548508834793752884088382630374346511302272938747448938524567790562560815853437306124226971589988182378887945074050321 : Int) * 1099511627776 < ((3496051800560 : Int)+1) * 2195572156297796440156732172721182072575464528644286010080631581787243614294499274841283458544190296553667277595946283761408644096687885570440440158617600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1179514232415519241920403100645224387076631736042036697778273355521351752755569865372985601430313842424133610408232517927866623561020211753619648649829134927250699954683903 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082F02LogY) * q11EdgeS001G014082F02LogP6) / ((1 : Rat) - (q11EdgeS001G014082F02LogY ^ 2))))) + ((q11EdgeS001G014082F02LogK : Rat) * L2.lo))) = N3.frac (3496051800560) 1099511627776 := root129_rdn_cert (3496051800560 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2195572156297796440156732172721182072575464528644286010080631581787243614294499274841283458544190296553667277595946283761408644096687885570440440158617600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3496051800605 : Int)-1) * 2195572156297796440156732172721182072575464528644286010080631581787243614294499274841283458544190296553667277595946283761408644096687885570440440158617600000000000000000000 < (6981130345941895558574334094135152418097498040976443888540099806868776322088322001607506670377540203948338790922789738591811859190599644761385990292555896568512303036562159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2085418475645989323330134885465219068392727802293314166949749336292324686462836249810035344447784659817564898737567202121243827987050802536496444027024618413047085094928383 rfl
  have hInt119 : (6981130345941895558574334094135152418097498040976443888540099806868776322088322001607506670377540203948338790922789738591811859190599644761385990292555896568512303036562159 : Int) * 1099511627776 ≤ (3496051800605 : Int) * 2195572156297796440156732172721182072575464528644286010080631581787243614294499274841283458544190296553667277595946283761408644096687885570440440158617600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110153680651807116826597287255963004182736726350971843130882245494918927831663025031248114096405636736102378858379081640164816109637083033943996131592981586952914905071616 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082F02LogY) * q11EdgeS001G014082F02LogP6) / ((1 : Rat) - (q11EdgeS001G014082F02LogY ^ 2))))) + ((q11EdgeS001G014082F02LogUp - q11EdgeS001G014082F02LogDown) / q11EdgeS001G014082F02LogDown)) + ((q11EdgeS001G014082F02LogK : Rat) * L2.hi))) = N3.frac (3496051800605) 1099511627776 := root129_rup_cert (3496051800605 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G014082F02LogPositive.lo = N3.frac (218503237535) (68719476736) := rfl
  have hBridge122 : q11EdgeS001G014082F02LogPositive.hi = N3.frac (3496051800605) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3496051800560 : Int) * 68719476736 = (218503237535 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082F02LogY) * q11EdgeS001G014082F02LogP6) / ((1 : Rat) - (q11EdgeS001G014082F02LogY ^ 2))))) + ((q11EdgeS001G014082F02LogK : Rat) * L2.lo))) = q11EdgeS001G014082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3496051800605 : Int) * 1099511627776 = (3496051800605 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G014082F02LogY * q11EdgeS001G014082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082F02LogY) * q11EdgeS001G014082F02LogP6) / ((1 : Rat) - (q11EdgeS001G014082F02LogY ^ 2))))) + ((q11EdgeS001G014082F02LogUp - q11EdgeS001G014082F02LogDown) / q11EdgeS001G014082F02LogDown)) + ((q11EdgeS001G014082F02LogK : Rat) * L2.hi))) = q11EdgeS001G014082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G014082F02LogValue : QI := ⟨((218503237535 : Rat) / 68719476736), ((3496051800605 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G014082F02LogValue_exact : logI q11EdgeS001G014082F02LogArgument = q11EdgeS001G014082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G014082F02LogArgument q11EdgeS001G014082F02LogK q11EdgeS001G014082F02LogPositive q11EdgeS001G014082F02LogValue q11EdgeS001G014082F02LogK_exact q11EdgeS001G014082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082F02LogArgument = N3.frac (3769107593447404304399202934804660772521) (156797152873339593881901886338025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (156797152873339593881901886338025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156797152873339593881901886338024999999 rfl
  have hInt7 : (0 : Int) * 156797152873339593881901886338025000000 < (3769107593447404304399202934804660772521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3769107593447404304399202934804660772520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G014082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G014082F02LogPositive.lo = N3.frac (218503237535) (68719476736) := rfl
  have hBridge10 : q11EdgeS001G014082F02LogPositive.hi = N3.frac (3496051800605) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G014082F02LogValue.lo = N3.frac (218503237535) (68719476736) := rfl
  have hBridge12 : q11EdgeS001G014082F02LogValue.hi = N3.frac (3496051800605) (1099511627776) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (218503237535 : Int) * 68719476736 = (218503237535 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS001G014082F02LogPositive.lo = q11EdgeS001G014082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3496051800605 : Int) * 1099511627776 = (3496051800605 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G014082F02LogPositive.hi = q11EdgeS001G014082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G014082F02AtanMagnitude : Rat := ((61381383049169480461 : Rat) / 1197250357500000000)
def q11EdgeS001G014082F02AtanReduced : Rat := ((1197250357500000000 : Rat) / 61381383049169480461)
def q11EdgeS001G014082F02AtanRatio : Rat := ((1197250357500000000 : Rat) / 61381383049169480461)
def q11EdgeS001G014082F02AtanDown : Rat := ((10723045197 : Rat) / 549755813888)
def q11EdgeS001G014082F02AtanUp : Rat := ((21446090395 : Rat) / 1099511627776)
def q11EdgeS001G014082F02AtanIndex : Nat := 0
theorem q11EdgeS001G014082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G014082F02AtanArgument = q11EdgeS001G014082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G014082F02AtanArgument = N3.frac (61381383049169480461) (1197250357500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1197250357500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197250357499999999 rfl
  have hInt5 : (0 : Int) * 1197250357500000000 ≤ (61381383049169480461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61381383049169480461 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G014082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G014082F02AtanMagnitude = N3.frac (61381383049169480461) (1197250357500000000) := rfl
  have hInt8 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (61381383049169480461 : Int) * 1197250357500000000 = (61381383049169480461 : Int) * 1197250357500000000 := rfl
  have hBridge11 : q11EdgeS001G014082F02AtanArgument = q11EdgeS001G014082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G014082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G014082F02AtanMagnitude = q11EdgeS001G014082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G014082F02AtanMagnitude = N3.frac (61381383049169480461) (1197250357500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1197250357500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197250357499999999 rfl
  have hInt5 : (1 : Int) * 1197250357500000000 < (61381383049169480461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60184132691669480460 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G014082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61381383049169480461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (61381383049169480461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1197250357500000000 * (61381383049169480461 : Int) = (1197250357500000000 : Int) * 1 * (61381383049169480461 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G014082F02AtanMagnitude) = N3.frac (1197250357500000000) (61381383049169480461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G014082F02AtanReduced = N3.frac (1197250357500000000) (61381383049169480461) := rfl
  have hInt14 : (61381383049169480461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (61381383049169480461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1197250357500000000 : Int) * 61381383049169480461 = (1197250357500000000 : Int) * 61381383049169480461 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G014082F02AtanMagnitude) = q11EdgeS001G014082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G014082F02AtanIndex_exact : atIdx q11EdgeS001G014082F02AtanReduced = q11EdgeS001G014082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G014082F02AtanReduced = N3.frac (1197250357500000000) (61381383049169480461) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (61381383049169480461 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61381383049169480460 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1197250357500000000 : Int) * 8 < (1 : Int) * 61381383049169480461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51803380189169480460 rfl
  have hBridge13 : q11EdgeS001G014082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G014082F02AtanIndex]
theorem q11EdgeS001G014082F02AtanRatio_exact : (q11EdgeS001G014082F02AtanReduced - (q11EdgeS001G014082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G014082F02AtanReduced * ((q11EdgeS001G014082F02AtanIndex : Rat) / 4)) = q11EdgeS001G014082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G014082F02AtanReduced = N3.frac (1197250357500000000) (61381383049169480461) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G014082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G014082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G014082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G014082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (61381383049169480461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61381383049169480461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1197250357500000000 : Int) * 1 - (0 : Int) * 61381383049169480461) * (61381383049169480461 : Int) = (1197250357500000000 : Int) * 61381383049169480461 * 1 := rfl
  have hBridge16 : (q11EdgeS001G014082F02AtanReduced - ((q11EdgeS001G014082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1197250357500000000) (61381383049169480461) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (61381383049169480461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1197250357500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 61381383049169480461 * 1 := rfl
  have hBridge22 : (q11EdgeS001G014082F02AtanReduced * ((q11EdgeS001G014082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G014082F02AtanReduced * ((q11EdgeS001G014082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (61381383049169480461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61381383049169480461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1197250357500000000 : Int) * 1 * (61381383049169480461 : Int) = (1197250357500000000 : Int) * 61381383049169480461 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G014082F02AtanReduced - ((q11EdgeS001G014082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G014082F02AtanReduced * ((q11EdgeS001G014082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1197250357500000000) (61381383049169480461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G014082F02AtanRatio = N3.frac (1197250357500000000) (61381383049169480461) := rfl
  have hInt35 : (61381383049169480461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (61381383049169480461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1197250357500000000 : Int) * 61381383049169480461 = (1197250357500000000 : Int) * 61381383049169480461 := rfl
  have hBridge38 : ((q11EdgeS001G014082F02AtanReduced - ((q11EdgeS001G014082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G014082F02AtanReduced * ((q11EdgeS001G014082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G014082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G014082F02AtanDown_exact : rdn q11EdgeS001G014082F02AtanRatio = q11EdgeS001G014082F02AtanDown := by
  have hBridge1 : q11EdgeS001G014082F02AtanRatio = N3.frac (1197250357500000000) (61381383049169480461) := rfl
  have hInt2 : 0 < (61381383049169480461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (21446090394 : Int) * 61381383049169480461 ≤ (1197250357500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48994905327377208366 rfl
  have hInt4 : (1197250357500000000 : Int) * 1099511627776 < ((21446090394 : Int)+1) * 61381383049169480461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12386477721792272094 rfl
  have hBridge5 : (rdn q11EdgeS001G014082F02AtanRatio) = N3.frac (21446090394) 1099511627776 := root129_rdn_cert (21446090394 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G014082F02AtanDown = N3.frac (10723045197) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21446090394 : Int) * 549755813888 = (10723045197 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G014082F02AtanRatio) = q11EdgeS001G014082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G014082F02AtanUp_exact : rup q11EdgeS001G014082F02AtanRatio = q11EdgeS001G014082F02AtanUp := by
  have hBridge1 : q11EdgeS001G014082F02AtanRatio = N3.frac (1197250357500000000) (61381383049169480461) := rfl
  have hInt2 : 0 < (61381383049169480461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((21446090395 : Int)-1) * 61381383049169480461 < (1197250357500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48994905327377208365 rfl
  have hInt4 : (1197250357500000000 : Int) * 1099511627776 ≤ (21446090395 : Int) * 61381383049169480461 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12386477721792272095 rfl
  have hBridge5 : (rup q11EdgeS001G014082F02AtanRatio) = N3.frac (21446090395) 1099511627776 := root129_rup_cert (21446090395 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G014082F02AtanUp = N3.frac (21446090395) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21446090395 : Int) * 1099511627776 = (21446090395 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G014082F02AtanRatio) = q11EdgeS001G014082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G014082F02AtanH0 : Rat := ((970742339135516326703855055357731899675381502720060261080499495823411417134881947576794394551122429636551317737381964293 : Rat) / (385 * 2 ^ 390))
def q11EdgeS001G014082F02AtanH1 : Rat := ((3211591176841316446722585274017321123285825003248237799962836936892402389842786330410997413203849 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS001G014082F02AtanH2 : Rat := ((2125160377725374390060756227113130769413942665895522666220134564918410293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G014082F02AtanH3 : Rat := ((1004485148195658684873829230198151526429867357175 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G014082F02AtanH4 : Rat := ((3323511150655558087522703 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G014082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G014082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G014082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G014082F02AtanP1 : Rat := ((114983698296904768809 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G014082F02AtanP2 : Rat := ((13221250874033620631140193105525739278481 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G014082F02AtanP3 : Rat := ((1520228321607570310618334674489345436487332563614211773699129 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G014082F02AtanP4 : Rat := ((174801474674134777473694549772760174252585005274192982952039823935947722469667361 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G014082F02AtanP5 : Rat := ((20099320025784753089928751773250965882051312988042518507030808856849646524903668961847660332838143049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G014082F02AtanP6 : Rat := ((2311094149817770227770660470374897970709118608666950404561504341083811132109486828550958991830889155825884054780215358641 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G014082F02AtanH6_exact : hsum (-q11EdgeS001G014082F02AtanDown ^ 2) 6 0 = q11EdgeS001G014082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G014082F02AtanDown = N3.frac (10723045197) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10723045197 : Int) * (10723045197 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114983698296904768809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanDown) = N3.frac (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F02AtanDown ^ 2) = (q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanDown) := pow_two q11EdgeS001G014082F02AtanDown
  have hBridge8 : (q11EdgeS001G014082F02AtanDown ^ 2) = N3.frac (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082F02AtanDown ^ 2)) = N3.frac (-114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G014082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G014082F02AtanH5_exact : hsum (-q11EdgeS001G014082F02AtanDown ^ 2) 5 1 = q11EdgeS001G014082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G014082F02AtanDown = N3.frac (10723045197) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10723045197 : Int) * (10723045197 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114983698296904768809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanDown) = N3.frac (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F02AtanDown ^ 2) = (q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanDown) := pow_two q11EdgeS001G014082F02AtanDown
  have hBridge8 : (q11EdgeS001G014082F02AtanDown ^ 2) = N3.frac (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082F02AtanDown ^ 2)) = N3.frac (-114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-114983698296904768809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G014082F02AtanDown ^ 2)) * q11EdgeS001G014082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G014082F02AtanDown ^ 2)) * q11EdgeS001G014082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G014082F02AtanDown ^ 2)) * q11EdgeS001G014082F02AtanH6)) = q11EdgeS001G014082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082F02AtanDown ^ 2) 5 0 q11EdgeS001G014082F02AtanH6 q11EdgeS001G014082F02AtanH5 q11EdgeS001G014082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_346901c7a1233fde : q11EdgeS001G014082F02AtanH4 = N3.frac (3323511150655558087522703) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G014082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F02AtanH4_exact : hsum (-q11EdgeS001G014082F02AtanDown ^ 2) 4 2 = q11EdgeS001G014082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G014082F02AtanDown = N3.frac (10723045197) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10723045197 : Int) * (10723045197 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114983698296904768809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanDown) = N3.frac (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F02AtanDown ^ 2) = (q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanDown) := pow_two q11EdgeS001G014082F02AtanDown
  have hBridge8 : (q11EdgeS001G014082F02AtanDown ^ 2) = N3.frac (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082F02AtanDown ^ 2)) = N3.frac (-114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082F02AtanH4 = N3.frac (3323511150655558087522703) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_346901c7a1233fde
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-114983698296904768809 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-114983698296904768809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G014082F02AtanDown ^ 2)) * q11EdgeS001G014082F02AtanH5) = N3.frac (-114983698296904768809) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-114983698296904768809 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323511150655558087522703 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G014082F02AtanDown ^ 2)) * q11EdgeS001G014082F02AtanH5)) = N3.frac (3323511150655558087522703) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323511150655558087522703 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323511150655558087522703 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G014082F02AtanDown ^ 2)) * q11EdgeS001G014082F02AtanH5)) = q11EdgeS001G014082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082F02AtanDown ^ 2) 4 1 q11EdgeS001G014082F02AtanH5 q11EdgeS001G014082F02AtanH4 q11EdgeS001G014082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4fb56e7eadf166e7 : q11EdgeS001G014082F02AtanH3 = N3.frac (1004485148195658684873829230198151526429867357175) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G014082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F02AtanH3_exact : hsum (-q11EdgeS001G014082F02AtanDown ^ 2) 3 3 = q11EdgeS001G014082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G014082F02AtanDown = N3.frac (10723045197) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10723045197 : Int) * (10723045197 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114983698296904768809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanDown) = N3.frac (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F02AtanDown ^ 2) = (q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanDown) := pow_two q11EdgeS001G014082F02AtanDown
  have hBridge8 : (q11EdgeS001G014082F02AtanDown ^ 2) = N3.frac (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082F02AtanDown ^ 2)) = N3.frac (-114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082F02AtanH3 = N3.frac (1004485148195658684873829230198151526429867357175) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4fb56e7eadf166e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082F02AtanH4 = N3.frac (3323511150655558087522703) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_346901c7a1233fde
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-114983698296904768809 : Int) * (3323511150655558087522703 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-42461067048153055886298899184721369083752303 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082F02AtanDown ^ 2)) * q11EdgeS001G014082F02AtanH4) = N3.frac (-42461067048153055886298899184721369083752303) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-42461067048153055886298899184721369083752303 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004485148195658684873829230198151526429867357175 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G014082F02AtanDown ^ 2)) * q11EdgeS001G014082F02AtanH4)) = N3.frac (1004485148195658684873829230198151526429867357175) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004485148195658684873829230198151526429867357175 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004485148195658684873829230198151526429867357175 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G014082F02AtanDown ^ 2)) * q11EdgeS001G014082F02AtanH4)) = q11EdgeS001G014082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082F02AtanDown ^ 2) 3 2 q11EdgeS001G014082F02AtanH4 q11EdgeS001G014082F02AtanH3 q11EdgeS001G014082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7435e1473328bac0 : q11EdgeS001G014082F02AtanH2 = N3.frac (2125160377725374390060756227113130769413942665895522666220134564918410293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G014082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F02AtanH2_exact : hsum (-q11EdgeS001G014082F02AtanDown ^ 2) 2 4 = q11EdgeS001G014082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G014082F02AtanDown = N3.frac (10723045197) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10723045197 : Int) * (10723045197 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114983698296904768809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanDown) = N3.frac (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F02AtanDown ^ 2) = (q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanDown) := pow_two q11EdgeS001G014082F02AtanDown
  have hBridge8 : (q11EdgeS001G014082F02AtanDown ^ 2) = N3.frac (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082F02AtanDown ^ 2)) = N3.frac (-114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082F02AtanH2 = N3.frac (2125160377725374390060756227113130769413942665895522666220134564918410293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7435e1473328bac0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082F02AtanH3 = N3.frac (1004485148195658684873829230198151526429867357175) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4fb56e7eadf166e7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-114983698296904768809 : Int) * (1004485148195658684873829230198151526429867357175 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-115499417223851293829715693638613988199779506591278553984579202354575 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082F02AtanDown ^ 2)) * q11EdgeS001G014082F02AtanH3) = N3.frac (-115499417223851293829715693638613988199779506591278553984579202354575) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-115499417223851293829715693638613988199779506591278553984579202354575 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125160377725374390060756227113130769413942665895522666220134564918410293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G014082F02AtanDown ^ 2)) * q11EdgeS001G014082F02AtanH3)) = N3.frac (2125160377725374390060756227113130769413942665895522666220134564918410293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125160377725374390060756227113130769413942665895522666220134564918410293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125160377725374390060756227113130769413942665895522666220134564918410293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G014082F02AtanDown ^ 2)) * q11EdgeS001G014082F02AtanH3)) = q11EdgeS001G014082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082F02AtanDown ^ 2) 2 3 q11EdgeS001G014082F02AtanH3 q11EdgeS001G014082F02AtanH2 q11EdgeS001G014082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_42a6c3d4c5f8032a : q11EdgeS001G014082F02AtanH1 = N3.frac (3211591176841316446722585274017321123285825003248237799962836936892402389842786330410997413203849) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G014082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F02AtanH1_exact : hsum (-q11EdgeS001G014082F02AtanDown ^ 2) 1 5 = q11EdgeS001G014082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G014082F02AtanDown = N3.frac (10723045197) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10723045197 : Int) * (10723045197 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114983698296904768809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanDown) = N3.frac (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F02AtanDown ^ 2) = (q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanDown) := pow_two q11EdgeS001G014082F02AtanDown
  have hBridge8 : (q11EdgeS001G014082F02AtanDown ^ 2) = N3.frac (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082F02AtanDown ^ 2)) = N3.frac (-114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082F02AtanH1 = N3.frac (3211591176841316446722585274017321123285825003248237799962836936892402389842786330410997413203849) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_42a6c3d4c5f8032a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082F02AtanH2 = N3.frac (2125160377725374390060756227113130769413942665895522666220134564918410293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7435e1473328bac0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-114983698296904768809 : Int) * (2125160377725374390060756227113130769413942665895522666220134564918410293 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-244358799704910626434279592243953855299531609065676613443702040494248210668373923990970951037 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082F02AtanDown ^ 2)) * q11EdgeS001G014082F02AtanH2) = N3.frac (-244358799704910626434279592243953855299531609065676613443702040494248210668373923990970951037) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-244358799704910626434279592243953855299531609065676613443702040494248210668373923990970951037 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3211591176841316446722585274017321123285825003248237799962836936892402389842786330410997413203849 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G014082F02AtanDown ^ 2)) * q11EdgeS001G014082F02AtanH2)) = N3.frac (3211591176841316446722585274017321123285825003248237799962836936892402389842786330410997413203849) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3211591176841316446722585274017321123285825003248237799962836936892402389842786330410997413203849 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3211591176841316446722585274017321123285825003248237799962836936892402389842786330410997413203849 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G014082F02AtanDown ^ 2)) * q11EdgeS001G014082F02AtanH2)) = q11EdgeS001G014082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082F02AtanDown ^ 2) 1 4 q11EdgeS001G014082F02AtanH2 q11EdgeS001G014082F02AtanH1 q11EdgeS001G014082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_866b66afc5c802d6 : q11EdgeS001G014082F02AtanH0 = N3.frac (970742339135516326703855055357731899675381502720060261080499495823411417134881947576794394551122429636551317737381964293) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G014082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F02AtanH0_exact : hsum (-q11EdgeS001G014082F02AtanDown ^ 2) 0 6 = q11EdgeS001G014082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G014082F02AtanDown = N3.frac (10723045197) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10723045197 : Int) * (10723045197 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114983698296904768809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanDown) = N3.frac (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F02AtanDown ^ 2) = (q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanDown) := pow_two q11EdgeS001G014082F02AtanDown
  have hBridge8 : (q11EdgeS001G014082F02AtanDown ^ 2) = N3.frac (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082F02AtanDown ^ 2)) = N3.frac (-114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082F02AtanH0 = N3.frac (970742339135516326703855055357731899675381502720060261080499495823411417134881947576794394551122429636551317737381964293) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_866b66afc5c802d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082F02AtanH1 = N3.frac (3211591176841316446722585274017321123285825003248237799962836936892402389842786330410997413203849) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_42a6c3d4c5f8032a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-114983698296904768809 : Int) * (3211591176841316446722585274017321123285825003248237799962836936892402389842786330410997413203849 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-123093543643641086700492709806744481783272904208344817746453657203167314809321888453125969241891752923995943777981947 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082F02AtanDown ^ 2)) * q11EdgeS001G014082F02AtanH1) = N3.frac (-123093543643641086700492709806744481783272904208344817746453657203167314809321888453125969241891752923995943777981947) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-123093543643641086700492709806744481783272904208344817746453657203167314809321888453125969241891752923995943777981947 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970742339135516326703855055357731899675381502720060261080499495823411417134881947576794394551122429636551317737381964293 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G014082F02AtanDown ^ 2)) * q11EdgeS001G014082F02AtanH1)) = N3.frac (970742339135516326703855055357731899675381502720060261080499495823411417134881947576794394551122429636551317737381964293) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970742339135516326703855055357731899675381502720060261080499495823411417134881947576794394551122429636551317737381964293 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970742339135516326703855055357731899675381502720060261080499495823411417134881947576794394551122429636551317737381964293 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G014082F02AtanDown ^ 2)) * q11EdgeS001G014082F02AtanH1)) = q11EdgeS001G014082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082F02AtanDown ^ 2) 0 5 q11EdgeS001G014082F02AtanH1 q11EdgeS001G014082F02AtanH0 q11EdgeS001G014082F02AtanH1_exact hBridge33
theorem q11EdgeS001G014082F02AtanP0_exact : (q11EdgeS001G014082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G014082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G014082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G014082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0d55451e9be67844 : q11EdgeS001G014082F02AtanP1 = N3.frac (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G014082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F02AtanP1_exact : (q11EdgeS001G014082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G014082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G014082F02AtanP1 = N3.frac (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0d55451e9be67844
  have hBridge2 : q11EdgeS001G014082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G014082F02AtanDown = N3.frac (10723045197) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10723045197 : Int) * (10723045197 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114983698296904768809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanDown) = N3.frac (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F02AtanDown ^ 2) = (q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanDown) := pow_two q11EdgeS001G014082F02AtanDown
  have hBridge10 : (q11EdgeS001G014082F02AtanDown ^ 2) = N3.frac (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (114983698296904768809 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114983698296904768809 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F02AtanP0 * (q11EdgeS001G014082F02AtanDown ^ 2)) = N3.frac (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (114983698296904768809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (114983698296904768809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082F02AtanP0 * (q11EdgeS001G014082F02AtanDown ^ 2)) = q11EdgeS001G014082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F02AtanDown ^ 2) 0 q11EdgeS001G014082F02AtanP0 q11EdgeS001G014082F02AtanP1 q11EdgeS001G014082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7cdb189103dea82f : q11EdgeS001G014082F02AtanP2 = N3.frac (13221250874033620631140193105525739278481) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G014082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F02AtanP2_exact : (q11EdgeS001G014082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G014082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G014082F02AtanP2 = N3.frac (13221250874033620631140193105525739278481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7cdb189103dea82f
  have hBridge2 : q11EdgeS001G014082F02AtanP1 = N3.frac (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0d55451e9be67844
  have hBridge3 : q11EdgeS001G014082F02AtanDown = N3.frac (10723045197) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10723045197 : Int) * (10723045197 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114983698296904768809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanDown) = N3.frac (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F02AtanDown ^ 2) = (q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanDown) := pow_two q11EdgeS001G014082F02AtanDown
  have hBridge10 : (q11EdgeS001G014082F02AtanDown ^ 2) = N3.frac (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (114983698296904768809 : Int) * (114983698296904768809 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (13221250874033620631140193105525739278481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F02AtanP1 * (q11EdgeS001G014082F02AtanDown ^ 2)) = N3.frac (13221250874033620631140193105525739278481) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13221250874033620631140193105525739278481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (13221250874033620631140193105525739278481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082F02AtanP1 * (q11EdgeS001G014082F02AtanDown ^ 2)) = q11EdgeS001G014082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F02AtanDown ^ 2) 1 q11EdgeS001G014082F02AtanP1 q11EdgeS001G014082F02AtanP2 q11EdgeS001G014082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e7c972dd9d601272 : q11EdgeS001G014082F02AtanP3 = N3.frac (1520228321607570310618334674489345436487332563614211773699129) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G014082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F02AtanP3_exact : (q11EdgeS001G014082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G014082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G014082F02AtanP3 = N3.frac (1520228321607570310618334674489345436487332563614211773699129) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e7c972dd9d601272
  have hBridge2 : q11EdgeS001G014082F02AtanP2 = N3.frac (13221250874033620631140193105525739278481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7cdb189103dea82f
  have hBridge3 : q11EdgeS001G014082F02AtanDown = N3.frac (10723045197) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10723045197 : Int) * (10723045197 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114983698296904768809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanDown) = N3.frac (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F02AtanDown ^ 2) = (q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanDown) := pow_two q11EdgeS001G014082F02AtanDown
  have hBridge10 : (q11EdgeS001G014082F02AtanDown ^ 2) = N3.frac (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13221250874033620631140193105525739278481 : Int) * (114983698296904768809 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1520228321607570310618334674489345436487332563614211773699129 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F02AtanP2 * (q11EdgeS001G014082F02AtanDown ^ 2)) = N3.frac (1520228321607570310618334674489345436487332563614211773699129) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1520228321607570310618334674489345436487332563614211773699129 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1520228321607570310618334674489345436487332563614211773699129 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082F02AtanP2 * (q11EdgeS001G014082F02AtanDown ^ 2)) = q11EdgeS001G014082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F02AtanDown ^ 2) 2 q11EdgeS001G014082F02AtanP2 q11EdgeS001G014082F02AtanP3 q11EdgeS001G014082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_596898f3d52b4387 : q11EdgeS001G014082F02AtanP4 = N3.frac (174801474674134777473694549772760174252585005274192982952039823935947722469667361) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G014082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F02AtanP4_exact : (q11EdgeS001G014082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G014082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G014082F02AtanP4 = N3.frac (174801474674134777473694549772760174252585005274192982952039823935947722469667361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_596898f3d52b4387
  have hBridge2 : q11EdgeS001G014082F02AtanP3 = N3.frac (1520228321607570310618334674489345436487332563614211773699129) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e7c972dd9d601272
  have hBridge3 : q11EdgeS001G014082F02AtanDown = N3.frac (10723045197) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10723045197 : Int) * (10723045197 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114983698296904768809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanDown) = N3.frac (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F02AtanDown ^ 2) = (q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanDown) := pow_two q11EdgeS001G014082F02AtanDown
  have hBridge10 : (q11EdgeS001G014082F02AtanDown ^ 2) = N3.frac (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1520228321607570310618334674489345436487332563614211773699129 : Int) * (114983698296904768809 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (174801474674134777473694549772760174252585005274192982952039823935947722469667361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F02AtanP3 * (q11EdgeS001G014082F02AtanDown ^ 2)) = N3.frac (174801474674134777473694549772760174252585005274192982952039823935947722469667361) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (174801474674134777473694549772760174252585005274192982952039823935947722469667361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (174801474674134777473694549772760174252585005274192982952039823935947722469667361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082F02AtanP3 * (q11EdgeS001G014082F02AtanDown ^ 2)) = q11EdgeS001G014082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F02AtanDown ^ 2) 3 q11EdgeS001G014082F02AtanP3 q11EdgeS001G014082F02AtanP4 q11EdgeS001G014082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_83911c3b091f44e1 : q11EdgeS001G014082F02AtanP5 = N3.frac (20099320025784753089928751773250965882051312988042518507030808856849646524903668961847660332838143049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G014082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F02AtanP5_exact : (q11EdgeS001G014082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G014082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G014082F02AtanP5 = N3.frac (20099320025784753089928751773250965882051312988042518507030808856849646524903668961847660332838143049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_83911c3b091f44e1
  have hBridge2 : q11EdgeS001G014082F02AtanP4 = N3.frac (174801474674134777473694549772760174252585005274192982952039823935947722469667361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_596898f3d52b4387
  have hBridge3 : q11EdgeS001G014082F02AtanDown = N3.frac (10723045197) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10723045197 : Int) * (10723045197 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114983698296904768809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanDown) = N3.frac (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F02AtanDown ^ 2) = (q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanDown) := pow_two q11EdgeS001G014082F02AtanDown
  have hBridge10 : (q11EdgeS001G014082F02AtanDown ^ 2) = N3.frac (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (174801474674134777473694549772760174252585005274192982952039823935947722469667361 : Int) * (114983698296904768809 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (20099320025784753089928751773250965882051312988042518507030808856849646524903668961847660332838143049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F02AtanP4 * (q11EdgeS001G014082F02AtanDown ^ 2)) = N3.frac (20099320025784753089928751773250965882051312988042518507030808856849646524903668961847660332838143049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20099320025784753089928751773250965882051312988042518507030808856849646524903668961847660332838143049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (20099320025784753089928751773250965882051312988042518507030808856849646524903668961847660332838143049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082F02AtanP4 * (q11EdgeS001G014082F02AtanDown ^ 2)) = q11EdgeS001G014082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F02AtanDown ^ 2) 4 q11EdgeS001G014082F02AtanP4 q11EdgeS001G014082F02AtanP5 q11EdgeS001G014082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_575f3e3bf7046185 : q11EdgeS001G014082F02AtanP6 = N3.frac (2311094149817770227770660470374897970709118608666950404561504341083811132109486828550958991830889155825884054780215358641) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G014082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F02AtanP6_exact : (q11EdgeS001G014082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G014082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G014082F02AtanP6 = N3.frac (2311094149817770227770660470374897970709118608666950404561504341083811132109486828550958991830889155825884054780215358641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_575f3e3bf7046185
  have hBridge2 : q11EdgeS001G014082F02AtanP5 = N3.frac (20099320025784753089928751773250965882051312988042518507030808856849646524903668961847660332838143049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_83911c3b091f44e1
  have hBridge3 : q11EdgeS001G014082F02AtanDown = N3.frac (10723045197) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10723045197 : Int) * (10723045197 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114983698296904768809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanDown) = N3.frac (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F02AtanDown ^ 2) = (q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanDown) := pow_two q11EdgeS001G014082F02AtanDown
  have hBridge10 : (q11EdgeS001G014082F02AtanDown ^ 2) = N3.frac (114983698296904768809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20099320025784753089928751773250965882051312988042518507030808856849646524903668961847660332838143049 : Int) * (114983698296904768809 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2311094149817770227770660470374897970709118608666950404561504341083811132109486828550958991830889155825884054780215358641 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F02AtanP5 * (q11EdgeS001G014082F02AtanDown ^ 2)) = N3.frac (2311094149817770227770660470374897970709118608666950404561504341083811132109486828550958991830889155825884054780215358641) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2311094149817770227770660470374897970709118608666950404561504341083811132109486828550958991830889155825884054780215358641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2311094149817770227770660470374897970709118608666950404561504341083811132109486828550958991830889155825884054780215358641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082F02AtanP5 * (q11EdgeS001G014082F02AtanDown ^ 2)) = q11EdgeS001G014082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F02AtanDown ^ 2) 5 q11EdgeS001G014082F02AtanP5 q11EdgeS001G014082F02AtanP6 q11EdgeS001G014082F02AtanP5_exact hBridge19
def q11EdgeS001G014082F02AtanSeries : QI := ⟨((40898287402382874659246078636723233016061351054167811183746229018252719563970787778403196451133710042435931370478485046764091805440389927439166186492595267 : Rat) / (5005 * 2 ^ 507)), ((40898287404290144128788053954219738082803163839426622710980068882208166029511991172322744415375703279902574475074458013921197705880012160836492881693963197 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G014082F02AtanShifted : QI := ⟨((40898287402382874659246078636723233016061351054167811183746229018252719563970787778403196451133710042435931370478485046764091805440389927439166186492595267 : Rat) / (5005 * 2 ^ 507)), ((40898287404290144128788053954219738082803163839426622710980068882208166029511991172322744415375703279902574475074458013921197705880012160836492881693963197 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G014082F02AtanPositive : QI := ⟨((62049172350122292355868673023816707149345494434098193676625444111720353154268922158957822404050772943250493297580256650118939328586868652075798018132064522066456894889719 : Rat) / (95462799072265625 * 2 ^ 507)), ((62049172350158670634220023810268226671149694835826575351041303098877041684222193687282046565978672242331699311533166294500325630143208348060715685737829827032971900756233 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G014082F02AtanValue : QI := ⟨((852832727439 : Rat) / 549755813888), ((53302045465 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_02a94b5b27d0aef6 : q11EdgeS001G014082F02AtanSeries.lo = N3.frac (40898287402382874659246078636723233016061351054167811183746229018252719563970787778403196451133710042435931370478485046764091805440389927439166186492595267) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cbacebac55508103 : q11EdgeS001G014082F02AtanSeries.hi = N3.frac (40898287404290144128788053954219738082803163839426622710980068882208166029511991172322744415375703279902574475074458013921197705880012160836492881693963197) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F02AtanSeries_exact : atser q11EdgeS001G014082F02AtanRatio = q11EdgeS001G014082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G014082F02AtanRatio q11EdgeS001G014082F02AtanDown q11EdgeS001G014082F02AtanUp q11EdgeS001G014082F02AtanH0 q11EdgeS001G014082F02AtanP6 q11EdgeS001G014082F02AtanSeries
    q11EdgeS001G014082F02AtanDown_exact q11EdgeS001G014082F02AtanUp_exact q11EdgeS001G014082F02AtanH0_exact q11EdgeS001G014082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082F02AtanDown = N3.frac (10723045197) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G014082F02AtanUp = N3.frac (21446090395) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G014082F02AtanH0 = N3.frac (970742339135516326703855055357731899675381502720060261080499495823411417134881947576794394551122429636551317737381964293) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_866b66afc5c802d6
  have hBridge7 : q11EdgeS001G014082F02AtanP6 = N3.frac (2311094149817770227770660470374897970709118608666950404561504341083811132109486828550958991830889155825884054780215358641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_575f3e3bf7046185
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (10723045197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10723045197 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G014082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (10723045197 : Int) * (970742339135516326703855055357731899675381502720060261080499495823411417134881947576794394551122429636551317737381964293 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (10409313977191643479176855792737896163627785481884984618129816149050153356663159369125350921147936340073192063307854579566479150721 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanH0) = N3.frac (10409313977191643479176855792737896163627785481884984618129816149050153356663159369125350921147936340073192063307854579566479150721) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10723045197 : Int) * (2311094149817770227770660470374897970709118608666950404561504341083811132109486828550958991830889155825884054780215358641 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (24781967023018239466145776774371310474177460980769465108270446015753410734621765215028123287096178198618130581889873192101007497277 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanP6) = N3.frac (24781967023018239466145776774371310474177460980769465108270446015753410734621765215028123287096178198618130581889873192101007497277) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (24781967023018239466145776774371310474177460980769465108270446015753410734621765215028123287096178198618130581889873192101007497277 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (24781967023018239466145776774371310474177460980769465108270446015753410734621765215028123287096178198618130581889873192101007497277 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanP6) / (13 : Rat)) = N3.frac (24781967023018239466145776774371310474177460980769465108270446015753410734621765215028123287096178198618130581889873192101007497277) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((10409313977191643479176855792737896163627785481884984618129816149050153356663159369125350921147936340073192063307854579566479150721 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (24781967023018239466145776774371310474177460980769465108270446015753410734621765215028123287096178198618130581889873192101007497277 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (40898287402382874659246078636723233016061351054167811183746229018252719563970787778403196451133710042435931370478485046764091805440389927439166186492595267 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanH0) - ((q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanP6) / (13 : Rat))) = N3.frac (40898287402382874659246078636723233016061351054167811183746229018252719563970787778403196451133710042435931370478485046764091805440389927439166186492595267) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((10409313977191643479176855792737896163627785481884984618129816149050153356663159369125350921147936340073192063307854579566479150721 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (24781967023018239466145776774371310474177460980769465108270446015753410734621765215028123287096178198618130581889873192101007497277 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (40898287402382874659265160751330957060450283302284077092811345663207912052104156021835326577399368801651503025409549103977027765988445129797083962265498557 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanH0) + ((q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanP6) / (13 : Rat))) = N3.frac (40898287402382874659265160751330957060450283302284077092811345663207912052104156021835326577399368801651503025409549103977027765988445129797083962265498557) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((21446090395 : Int) * 549755813888 - (10723045197 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G014082F02AtanUp - q11EdgeS001G014082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((40898287402382874659265160751330957060450283302284077092811345663207912052104156021835326577399368801651503025409549103977027765988445129797083962265498557 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (40898287404290144128788053954219738082803163839426622710980068882208166029511991172322744415375703279902574475074458013921197705880012160836492881693963197 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanH0) + ((q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G014082F02AtanUp - q11EdgeS001G014082F02AtanDown)) = N3.frac (40898287404290144128788053954219738082803163839426622710980068882208166029511991172322744415375703279902574475074458013921197705880012160836492881693963197) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G014082F02AtanSeries.lo = N3.frac (40898287402382874659246078636723233016061351054167811183746229018252719563970787778403196451133710042435931370478485046764091805440389927439166186492595267) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_02a94b5b27d0aef6
  have hBridge52 : q11EdgeS001G014082F02AtanSeries.hi = N3.frac (40898287404290144128788053954219738082803163839426622710980068882208166029511991172322744415375703279902574475074458013921197705880012160836492881693963197) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cbacebac55508103
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (40898287402382874659246078636723233016061351054167811183746229018252719563970787778403196451133710042435931370478485046764091805440389927439166186492595267 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (40898287402382874659246078636723233016061351054167811183746229018252719563970787778403196451133710042435931370478485046764091805440389927439166186492595267 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanH0) - ((q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanP6) / (13 : Rat))) = q11EdgeS001G014082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (40898287404290144128788053954219738082803163839426622710980068882208166029511991172322744415375703279902574475074458013921197705880012160836492881693963197 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (40898287404290144128788053954219738082803163839426622710980068882208166029511991172322744415375703279902574475074458013921197705880012160836492881693963197 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanH0) + ((q11EdgeS001G014082F02AtanDown * q11EdgeS001G014082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G014082F02AtanUp - q11EdgeS001G014082F02AtanDown)) = q11EdgeS001G014082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a40f5036152c654c : q11EdgeS001G014082F02AtanShifted.lo = N3.frac (40898287402382874659246078636723233016061351054167811183746229018252719563970787778403196451133710042435931370478485046764091805440389927439166186492595267) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_49f892c279248ea1 : q11EdgeS001G014082F02AtanShifted.hi = N3.frac (40898287404290144128788053954219738082803163839426622710980068882208166029511991172322744415375703279902574475074458013921197705880012160836492881693963197) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F02AtanShifted_exact : atanS q11EdgeS001G014082F02AtanReduced = q11EdgeS001G014082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G014082F02AtanReduced q11EdgeS001G014082F02AtanRatio q11EdgeS001G014082F02AtanIndex q11EdgeS001G014082F02AtanSeries q11EdgeS001G014082F02AtanShifted
    q11EdgeS001G014082F02AtanIndex_exact q11EdgeS001G014082F02AtanRatio_exact q11EdgeS001G014082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082F02AtanSeries.lo = N3.frac (40898287402382874659246078636723233016061351054167811183746229018252719563970787778403196451133710042435931370478485046764091805440389927439166186492595267) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_02a94b5b27d0aef6
  have hBridge5 : q11EdgeS001G014082F02AtanSeries.hi = N3.frac (40898287404290144128788053954219738082803163839426622710980068882208166029511991172322744415375703279902574475074458013921197705880012160836492881693963197) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cbacebac55508103
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (40898287402382874659246078636723233016061351054167811183746229018252719563970787778403196451133710042435931370478485046764091805440389927439166186492595267 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (40898287402382874659246078636723233016061351054167811183746229018252719563970787778403196451133710042435931370478485046764091805440389927439166186492595267 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G014082F02AtanSeries.lo) = N3.frac (40898287402382874659246078636723233016061351054167811183746229018252719563970787778403196451133710042435931370478485046764091805440389927439166186492595267) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (40898287404290144128788053954219738082803163839426622710980068882208166029511991172322744415375703279902574475074458013921197705880012160836492881693963197 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (40898287404290144128788053954219738082803163839426622710980068882208166029511991172322744415375703279902574475074458013921197705880012160836492881693963197 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G014082F02AtanSeries.hi) = N3.frac (40898287404290144128788053954219738082803163839426622710980068882208166029511991172322744415375703279902574475074458013921197705880012160836492881693963197) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G014082F02AtanShifted.lo = N3.frac (40898287402382874659246078636723233016061351054167811183746229018252719563970787778403196451133710042435931370478485046764091805440389927439166186492595267) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a40f5036152c654c
  have hBridge17 : q11EdgeS001G014082F02AtanShifted.hi = N3.frac (40898287404290144128788053954219738082803163839426622710980068882208166029511991172322744415375703279902574475074458013921197705880012160836492881693963197) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_49f892c279248ea1
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (40898287402382874659246078636723233016061351054167811183746229018252719563970787778403196451133710042435931370478485046764091805440389927439166186492595267 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (40898287402382874659246078636723233016061351054167811183746229018252719563970787778403196451133710042435931370478485046764091805440389927439166186492595267 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G014082F02AtanSeries.lo) = q11EdgeS001G014082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (40898287404290144128788053954219738082803163839426622710980068882208166029511991172322744415375703279902574475074458013921197705880012160836492881693963197 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (40898287404290144128788053954219738082803163839426622710980068882208166029511991172322744415375703279902574475074458013921197705880012160836492881693963197 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G014082F02AtanSeries.hi) = q11EdgeS001G014082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G014082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c784732762acd775 : q11EdgeS001G014082F02AtanPositive.lo = N3.frac (62049172350122292355868673023816707149345494434098193676625444111720353154268922158957822404050772943250493297580256650118939328586868652075798018132064522066456894889719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_be64c424edfe5a5e : q11EdgeS001G014082F02AtanPositive.hi = N3.frac (62049172350158670634220023810268226671149694835826575351041303098877041684222193687282046565978672242331699311533166294500325630143208348060715685737829827032971900756233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F02AtanPositive_exact : atanP q11EdgeS001G014082F02AtanMagnitude = q11EdgeS001G014082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G014082F02AtanMagnitude q11EdgeS001G014082F02AtanReduced q11EdgeS001G014082F02AtanShifted q11EdgeS001G014082F02AtanPositive
    q11EdgeS001G014082F02AtanReduced_exact q11EdgeS001G014082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082F02AtanMagnitude = N3.frac (61381383049169480461) (1197250357500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1197250357500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197250357499999999 rfl
  have hInt7 : (1 : Int) * 1197250357500000000 < (61381383049169480461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60184132691669480460 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G014082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G014082F02AtanShifted.lo = N3.frac (40898287402382874659246078636723233016061351054167811183746229018252719563970787778403196451133710042435931370478485046764091805440389927439166186492595267) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a40f5036152c654c
  have hBridge24 : q11EdgeS001G014082F02AtanShifted.hi = N3.frac (40898287404290144128788053954219738082803163839426622710980068882208166029511991172322744415375703279902574475074458013921197705880012160836492881693963197) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_49f892c279248ea1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (40898287404290144128788053954219738082803163839426622710980068882208166029511991172322744415375703279902574475074458013921197705880012160836492881693963197 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62049172350122292355868673023816707149345494434098193676625444111720353154268922158957822404050772943250493297580256650118939328586868652075798018132064522066456894889719 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G014082F02AtanShifted.hi) = N3.frac (62049172350122292355868673023816707149345494434098193676625444111720353154268922158957822404050772943250493297580256650118939328586868652075798018132064522066456894889719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (40898287402382874659246078636723233016061351054167811183746229018252719563970787778403196451133710042435931370478485046764091805440389927439166186492595267 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62049172350158670634220023810268226671149694835826575351041303098877041684222193687282046565978672242331699311533166294500325630143208348060715685737829827032971900756233 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G014082F02AtanShifted.lo) = N3.frac (62049172350158670634220023810268226671149694835826575351041303098877041684222193687282046565978672242331699311533166294500325630143208348060715685737829827032971900756233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G014082F02AtanPositive.lo = N3.frac (62049172350122292355868673023816707149345494434098193676625444111720353154268922158957822404050772943250493297580256650118939328586868652075798018132064522066456894889719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c784732762acd775
  have hBridge46 : q11EdgeS001G014082F02AtanPositive.hi = N3.frac (62049172350158670634220023810268226671149694835826575351041303098877041684222193687282046565978672242331699311533166294500325630143208348060715685737829827032971900756233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_be64c424edfe5a5e
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (62049172350122292355868673023816707149345494434098193676625444111720353154268922158957822404050772943250493297580256650118939328586868652075798018132064522066456894889719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62049172350122292355868673023816707149345494434098193676625444111720353154268922158957822404050772943250493297580256650118939328586868652075798018132064522066456894889719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G014082F02AtanShifted.hi) = q11EdgeS001G014082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (62049172350158670634220023810268226671149694835826575351041303098877041684222193687282046565978672242331699311533166294500325630143208348060715685737829827032971900756233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62049172350158670634220023810268226671149694835826575351041303098877041684222193687282046565978672242331699311533166294500325630143208348060715685737829827032971900756233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G014082F02AtanShifted.lo) = q11EdgeS001G014082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G014082F02AtanValue_exact : atanI q11EdgeS001G014082F02AtanArgument = q11EdgeS001G014082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G014082F02AtanArgument q11EdgeS001G014082F02AtanMagnitude q11EdgeS001G014082F02AtanPositive q11EdgeS001G014082F02AtanValue
    q11EdgeS001G014082F02AtanMagnitude_exact q11EdgeS001G014082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082F02AtanArgument = N3.frac (61381383049169480461) (1197250357500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1197250357500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197250357499999999 rfl
  have hInt7 : (0 : Int) * 1197250357500000000 ≤ (61381383049169480461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61381383049169480461 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G014082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G014082F02AtanPositive.lo = N3.frac (62049172350122292355868673023816707149345494434098193676625444111720353154268922158957822404050772943250493297580256650118939328586868652075798018132064522066456894889719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c784732762acd775
  have hBridge10 : q11EdgeS001G014082F02AtanPositive.hi = N3.frac (62049172350158670634220023810268226671149694835826575351041303098877041684222193687282046565978672242331699311533166294500325630143208348060715685737829827032971900756233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_be64c424edfe5a5e
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1705665454878 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (62049172350122292355868673023816707149345494434098193676625444111720353154268922158957822404050772943250493297580256650118939328586868652075798018132064522066456894889719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 29449234467215546182459899464059714447896969363041214198189636760116103689263454089297682046978127473001140028120724176714795261603498768284946153191091749133473697234944 rfl
  have hInt13 : (62049172350122292355868673023816707149345494434098193676625444111720353154268922158957822404050772943250493297580256650118939328586868652075798018132064522066456894889719 : Int) * 1099511627776 < ((1705665454878 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10549105358273199079786229521834166794398668919296528163538569532171859325886438848179775990353782455075490474951634601120000561180086173687488613861708250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G014082F02AtanPositive.lo) = N3.frac (1705665454878) 1099511627776 := root129_rdn_cert (1705665454878 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1705665454880 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (62049172350158670634220023810268226671149694835826575351041303098877041684222193687282046565978672242331699311533166294500325630143208348060715685737829827032971900756233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 29449234687508925779901766805743341264087389735893040754390714002578251998396558925474188690632503155488760830275710378559460743601710080868826492096263023354471207927807 rfl
  have hInt17 : (62049172350158670634220023810268226671149694835826575351041303098877041684222193687282046565978672242331699311533166294500325630143208348060715685737829827032971900756233 : Int) * 1099511627776 ≤ (1705665454880 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10549105137979819482344362180150539978208248546444701607337492289709711016753334012003269346699406772587869672796648399275335079181874861103608274956536976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G014082F02AtanPositive.hi) = N3.frac (1705665454880) 1099511627776 := root129_rup_cert (1705665454880 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G014082F02AtanValue.lo = N3.frac (852832727439) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G014082F02AtanValue.hi = N3.frac (53302045465) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1705665454878 : Int) * 549755813888 = (852832727439 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G014082F02AtanPositive.lo) = q11EdgeS001G014082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1705665454880 : Int) * 34359738368 = (53302045465 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G014082F02AtanPositive.hi) = q11EdgeS001G014082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G014082F02 : EV := ⟨⟨((3342058463651 : Rat) / 1099511627776), ((1671029231881 : Rat) / 549755813888)⟩, ⟨((218503237535 : Rat) / 137438953472), ((3496051800605 : Rat) / 2199023255552)⟩, ⟨((852832727439 : Rat) / 549755813888), ((53302045465 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS001G014082F02AtU_exact : edge q11EdgeS001G014082F02U q11EdgeS001G014082Y = q11EdgeS001G014082F02 := by
  refine q11Edge082_exact q11EdgeS001G014082F02U q11EdgeS001G014082Y q11EdgeS001G014082F02LogArgument q11EdgeS001G014082F02AtanArgument q11EdgeS001G014082F02LogValue q11EdgeS001G014082F02AtanValue q11EdgeS001G014082F02
    q11EdgeS001G014082F02LogArgument_exact q11EdgeS001G014082F02AtanArgument_exact q11EdgeS001G014082F02LogValue_exact q11EdgeS001G014082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082F02U = N3.frac (61381383049169480461) (12521866988326445000) := rfl
  have hBridge5 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := rfl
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
  have hInt17 : 0 < (12521866988326445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12521866988326444999 rfl
  have hInt18 : (0 : Int) * 12521866988326445000 ≤ (61381383049169480461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61381383049169480461 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G014082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2504373397665289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2504373397665288 rfl
  have hInt22 : (0 : Int) * 2504373397665289 ≤ (239450071500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239450071500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G014082F02LogValue.lo = N3.frac (218503237535) (68719476736) := rfl
  have hBridge25 : q11EdgeS001G014082F02LogValue.hi = N3.frac (3496051800605) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (218503237535 : Int) * (137438953472 : Int) = (218503237535 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F02LogValue.lo) = N3.frac (218503237535) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3496051800605 : Int) * (2199023255552 : Int) = (3496051800605 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F02LogValue.hi) = N3.frac (3496051800605) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G014082F02AtanValue.lo = N3.frac (852832727439) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G014082F02AtanValue.hi = N3.frac (53302045465) (34359738368) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((218503237535 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (81064284063 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F02LogValue.lo) - (1 : Rat)) = N3.frac (81064284063) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1720992294391171041502167040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (61381383049169480461 : Int) * (81064284063 : Int) * (1720992294391171041502167040000 : Int) = (4975837871677687860320632193043 : Int) * 12521866988326445000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS001G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F02LogValue.lo) - (1 : Rat))) = N3.frac (4975837871677687860320632193043) (1720992294391171041502167040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (43024807359779276037554176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (239450071500000 : Int) * (852832727439 : Int) * (43024807359779276037554176 : Int) = (6381589298837767559015625 : Int) * 2504373397665289 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G014082Y * q11EdgeS001G014082F02AtanValue.lo) = N3.frac (6381589298837767559015625) (43024807359779276037554176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1720992294391171041502167040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (43024807359779276037554176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1720992294391171041502167040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((4975837871677687860320632193043 : Int) * 43024807359779276037554176 + (6381589298837767559015625 : Int) * 1720992294391171041502167040000) * (1720992294391171041502167040000 : Int) = (5231101443631198562681257193043 : Int) * 1720992294391171041502167040000 * 43024807359779276037554176 := rfl
  have hBridge57 : ((q11EdgeS001G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082F02AtanValue.lo)) = N3.frac (5231101443631198562681257193043) (1720992294391171041502167040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3496051800605 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1297028545053 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F02LogValue.hi) - (1 : Rat)) = N3.frac (1297028545053) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (27535876710258736664034672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (61381383049169480461 : Int) * (1297028545053 : Int) * (27535876710258736664034672640000 : Int) = (79613405949605168002342741709433 : Int) * 12521866988326445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F02LogValue.hi) - (1 : Rat))) = N3.frac (79613405949605168002342741709433) (27535876710258736664034672640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2689050459986204752347136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (239450071500000 : Int) * (53302045465 : Int) * (2689050459986204752347136 : Int) = (398849331177828148359375 : Int) * 2504373397665289 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS001G014082Y * q11EdgeS001G014082F02AtanValue.hi) = N3.frac (398849331177828148359375) (2689050459986204752347136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (27535876710258736664034672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2689050459986204752347136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27535876710258736664034672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((79613405949605168002342741709433 : Int) * 2689050459986204752347136 + (398849331177828148359375 : Int) * 27535876710258736664034672640000) * (27535876710258736664034672640000 : Int) = (83697623100866128241542741709433 : Int) * 27535876710258736664034672640000 * 2689050459986204752347136 := rfl
  have hBridge77 : ((q11EdgeS001G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082F02AtanValue.hi)) = N3.frac (83697623100866128241542741709433) (27535876710258736664034672640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1720992294391171041502167040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3342058463651 : Int) * 1720992294391171041502167040000 ≤ (5231101443631198562681257193043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 156044490046726479247329722368 rfl
  have hInt80 : (5231101443631198562681257193043 : Int) * 1099511627776 < ((3342058463651 : Int)+1) * 1720992294391171041502167040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564947804344444562254837317631 rfl
  have hBridge81 : (rdn ((q11EdgeS001G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082F02AtanValue.lo))) = N3.frac (3342058463651) 1099511627776 := root129_rdn_cert (3342058463651 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (27535876710258736664034672640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3342058463762 : Int)-1) * 27535876710258736664034672640000 < (83697623100866128241542741709433 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15845334089060419139668444971007 rfl
  have hInt84 : (83697623100866128241542741709433 : Int) * 1099511627776 ≤ (3342058463762 : Int) * 27535876710258736664034672640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11690542621198317524366227668992 rfl
  have hBridge85 : (rup ((q11EdgeS001G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082F02AtanValue.hi))) = N3.frac (3342058463762) 1099511627776 := root129_rup_cert (3342058463762 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G014082F02.g.lo = N3.frac (3342058463651) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3342058463651 : Int) * 1099511627776 = (3342058463651 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082F02AtanValue.lo))) = q11EdgeS001G014082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G014082F02.g.hi = N3.frac (1671029231881) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3342058463762 : Int) * 549755813888 = (1671029231881 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082F02AtanValue.hi))) = q11EdgeS001G014082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G014082F02.l.lo = N3.frac (218503237535) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (218503237535 : Int) * 137438953472 = (218503237535 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F02LogValue.lo) = q11EdgeS001G014082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G014082F02.l.hi = N3.frac (3496051800605) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3496051800605 : Int) * 2199023255552 = (3496051800605 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F02LogValue.hi) = q11EdgeS001G014082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G014082F02.a.lo = N3.frac (852832727439) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (852832727439 : Int) * 549755813888 = (852832727439 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G014082F02AtanValue.lo = q11EdgeS001G014082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G014082F02.a.hi = N3.frac (53302045465) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (53302045465 : Int) * 34359738368 = (53302045465 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS001G014082F02AtanValue.hi = q11EdgeS001G014082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G014082F02_exact : edge (q11EdgeS001G014082X + frequencyEdge 2) q11EdgeS001G014082Y = q11EdgeS001G014082F02 := by
  rw [q11EdgeS001G014082F02U_exact]
  exact q11EdgeS001G014082F02AtU_exact

end Li2Lean.P0.Q11Data
end
