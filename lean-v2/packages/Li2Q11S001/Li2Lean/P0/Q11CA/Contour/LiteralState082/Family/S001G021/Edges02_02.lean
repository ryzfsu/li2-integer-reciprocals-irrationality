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
def q11EdgeS001G021082P02U : Rat := ((15239609249001959941 : Rat) / 8017826439554045000)
def q11EdgeS001G021082P02LogArgument : Rat := ((232993559115589020546982192459368723481 : Rat) / 64285540814811894020098475862025000000)
def q11EdgeS001G021082P02AtanArgument : Rat := ((15239609249001959941 : Rat) / 864794226000000000)
theorem q11EdgeS001G021082P02U_exact : q11EdgeS001G021082X - pinnedEdge 2 = q11EdgeS001G021082P02U := by
  have hBridge1 : q11EdgeS001G021082X = N3.frac (19248522468778982441) (8017826439554045000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19248522468778982441 : Int) * 32 - (16 : Int) * 8017826439554045000) * (8017826439554045000 : Int) = (15239609249001959941 : Int) * 8017826439554045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G021082X - pinnedEdge 2) = N3.frac (15239609249001959941) (8017826439554045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G021082P02U = N3.frac (15239609249001959941) (8017826439554045000) := rfl
  have hInt9 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15239609249001959941 : Int) * 8017826439554045000 = (15239609249001959941 : Int) * 8017826439554045000 := rfl
  have hBridge12 : (q11EdgeS001G021082X - pinnedEdge 2) = q11EdgeS001G021082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G021082P02LogArgument_exact : q11EdgeS001G021082P02U ^ 2 + q11EdgeS001G021082Y ^ 2 = q11EdgeS001G021082P02LogArgument := by
  have hBridge1 : q11EdgeS001G021082P02U = N3.frac (15239609249001959941) (8017826439554045000) := rfl
  have hInt2 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15239609249001959941 : Int) * (15239609249001959941 : Int) * (64285540814811894020098475862025000000 : Int) = (232245690062266081470982192459368723481 : Int) * 8017826439554045000 * 8017826439554045000 := rfl
  have hBridge6 : (q11EdgeS001G021082P02U * q11EdgeS001G021082P02U) = N3.frac (232245690062266081470982192459368723481) (64285540814811894020098475862025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P02U ^ 2) = (q11EdgeS001G021082P02U * q11EdgeS001G021082P02U) := pow_two q11EdgeS001G021082P02U
  have hBridge8 : (q11EdgeS001G021082P02U ^ 2) = N3.frac (232245690062266081470982192459368723481) (64285540814811894020098475862025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((232245690062266081470982192459368723481 : Int) * 2571421632592475760803939034481 + (29914762132917563040000000000 : Int) * 64285540814811894020098475862025000000) * (64285540814811894020098475862025000000 : Int) = (232993559115589020546982192459368723481 : Int) * 64285540814811894020098475862025000000 * 2571421632592475760803939034481 := rfl
  have hBridge21 : ((q11EdgeS001G021082P02U ^ 2) + (q11EdgeS001G021082Y ^ 2)) = N3.frac (232993559115589020546982192459368723481) (64285540814811894020098475862025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G021082P02LogArgument = N3.frac (232993559115589020546982192459368723481) (64285540814811894020098475862025000000) := rfl
  have hInt23 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (232993559115589020546982192459368723481 : Int) * 64285540814811894020098475862025000000 = (232993559115589020546982192459368723481 : Int) * 64285540814811894020098475862025000000 := rfl
  have hBridge26 : ((q11EdgeS001G021082P02U ^ 2) + (q11EdgeS001G021082Y ^ 2)) = q11EdgeS001G021082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G021082P02AtanArgument_exact : q11EdgeS001G021082P02U / q11EdgeS001G021082Y = q11EdgeS001G021082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G021082P02U = N3.frac (15239609249001959941) (8017826439554045000) := rfl
  have hBridge2 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
  have hInt3 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (172958845200000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15239609249001959941 : Int) * 1603565287910809 * (864794226000000000 : Int) = (15239609249001959941 : Int) * 8017826439554045000 * (172958845200000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G021082P02U / q11EdgeS001G021082Y) = N3.frac (15239609249001959941) (864794226000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G021082P02AtanArgument = N3.frac (15239609249001959941) (864794226000000000) := rfl
  have hInt10 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15239609249001959941 : Int) * 864794226000000000 = (15239609249001959941 : Int) * 864794226000000000 := rfl
  have hBridge13 : (q11EdgeS001G021082P02U / q11EdgeS001G021082Y) = q11EdgeS001G021082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G021082P02LogK : Int := 2
def q11EdgeS001G021082P02LogDown : Rat := ((498127425307 : Rat) / 549755813888)
def q11EdgeS001G021082P02LogUp : Rat := ((996254850615 : Rat) / 1099511627776)
def q11EdgeS001G021082P02LogY : Rat := ((-51628388581 : Rat) / 1047883239195)
theorem q11EdgeS001G021082P02LogK_exact : logRed q11EdgeS001G021082P02LogArgument = q11EdgeS001G021082P02LogK := by
  have hBridge1 : q11EdgeS001G021082P02LogArgument = N3.frac (232993559115589020546982192459368723481) (64285540814811894020098475862025000000) := rfl
  have hInt2 : (64285540814811894020098475862025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-22073012572172482424934328617428245079 : Int) * 232993559115589020546982192459368723481 + (80000412136357905845930251418202468570 : Int) * 64285540814811894020098475862025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G021082P02LogArgument.num = (232993559115589020546982192459368723481 : Int) ∧ q11EdgeS001G021082P02LogArgument.den = (64285540814811894020098475862025000000 : Nat) := N3.canonical hInt2 (-22073012572172482424934328617428245079) (80000412136357905845930251418202468570) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 127 ≤ 232993559115589020546982192459368723481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (232993559115589020546982192459368723481 : Nat) < 2 ^ (127 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 232993559115589020546982192459368723481 = 127 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64285540814811894020098475862025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64285540814811894020098475862025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64285540814811894020098475862025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (257142163259247576080393903448100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (232993559115589020546982192459368723481 : Int) * 1 * (257142163259247576080393903448100000000 : Int) = (232993559115589020546982192459368723481 : Int) * 64285540814811894020098475862025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G021082P02LogArgument / pow2z (2 : Int)) = N3.frac (232993559115589020546982192459368723481) (257142163259247576080393903448100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (257142163259247576080393903448100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 257142163259247576080393903448099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (232993559115589020546982192459368723481 : Int) * 3 ≤ (4 : Int) * 257142163259247576080393903448100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 329587975690223242680629036414293829557 rfl
  have hBridge42 : (q11EdgeS001G021082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (257142163259247576080393903448100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 257142163259247576080393903448099999999 rfl
  have hInt45 : (2 : Int) * 257142163259247576080393903448100000000 ≤ (232993559115589020546982192459368723481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 184696350828271909480158770481906170443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G021082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (127 : Int) - 125 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G021082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G021082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 232993559115589020546982192459368723481 : Int) - (Nat.log2 64285540814811894020098475862025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G021082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G021082P02LogDown_exact : rdn (q11EdgeS001G021082P02LogArgument / pow2z q11EdgeS001G021082P02LogK) = q11EdgeS001G021082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G021082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G021082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G021082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P02LogArgument = N3.frac (232993559115589020546982192459368723481) (64285540814811894020098475862025000000) := rfl
  have hInt10 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (257142163259247576080393903448100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (232993559115589020546982192459368723481 : Int) * 1 * (257142163259247576080393903448100000000 : Int) = (232993559115589020546982192459368723481 : Int) * 64285540814811894020098475862025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P02LogArgument / pow2z q11EdgeS001G021082P02LogK) = N3.frac (232993559115589020546982192459368723481) (257142163259247576080393903448100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (257142163259247576080393903448100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (996254850614 : Int) * 257142163259247576080393903448100000000 ≤ (232993559115589020546982192459368723481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102473656631472381522612893844143008256 rfl
  have hInt18 : (232993559115589020546982192459368723481 : Int) * 1099511627776 < ((996254850614 : Int)+1) * 257142163259247576080393903448100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154668506627775194557781009603956991743 rfl
  have hBridge19 : (rdn (q11EdgeS001G021082P02LogArgument / pow2z q11EdgeS001G021082P02LogK)) = N3.frac (996254850614) 1099511627776 := root129_rdn_cert (996254850614 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G021082P02LogDown = N3.frac (498127425307) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (996254850614 : Int) * 549755813888 = (498127425307 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G021082P02LogArgument / pow2z q11EdgeS001G021082P02LogK)) = q11EdgeS001G021082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G021082P02LogUp_exact : rup (q11EdgeS001G021082P02LogArgument / pow2z q11EdgeS001G021082P02LogK) = q11EdgeS001G021082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G021082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G021082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G021082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P02LogArgument = N3.frac (232993559115589020546982192459368723481) (64285540814811894020098475862025000000) := rfl
  have hInt10 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (257142163259247576080393903448100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (232993559115589020546982192459368723481 : Int) * 1 * (257142163259247576080393903448100000000 : Int) = (232993559115589020546982192459368723481 : Int) * 64285540814811894020098475862025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P02LogArgument / pow2z q11EdgeS001G021082P02LogK) = N3.frac (232993559115589020546982192459368723481) (257142163259247576080393903448100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (257142163259247576080393903448100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((996254850615 : Int)-1) * 257142163259247576080393903448100000000 < (232993559115589020546982192459368723481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102473656631472381522612893844143008255 rfl
  have hInt18 : (232993559115589020546982192459368723481 : Int) * 1099511627776 ≤ (996254850615 : Int) * 257142163259247576080393903448100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154668506627775194557781009603956991744 rfl
  have hBridge19 : (rup (q11EdgeS001G021082P02LogArgument / pow2z q11EdgeS001G021082P02LogK)) = N3.frac (996254850615) 1099511627776 := root129_rup_cert (996254850615 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G021082P02LogUp = N3.frac (996254850615) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (996254850615 : Int) * 1099511627776 = (996254850615 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G021082P02LogArgument / pow2z q11EdgeS001G021082P02LogK)) = q11EdgeS001G021082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G021082P02LogY_exact : logCoordinate q11EdgeS001G021082P02LogDown = q11EdgeS001G021082P02LogY := by
  have hBridge1 : q11EdgeS001G021082P02LogDown = N3.frac (498127425307) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((498127425307 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-51628388581 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G021082P02LogDown - (1 : Rat)) = N3.frac (-51628388581) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((498127425307 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1047883239195 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G021082P02LogDown + (1 : Rat)) = N3.frac (1047883239195) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1047883239195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1047883239195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-51628388581 : Int) * 549755813888 * (1047883239195 : Int) = (-51628388581 : Int) * 549755813888 * (1047883239195 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G021082P02LogDown - (1 : Rat)) / (q11EdgeS001G021082P02LogDown + (1 : Rat))) = N3.frac (-51628388581) (1047883239195) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G021082P02LogDown = ((q11EdgeS001G021082P02LogDown - (1 : Rat)) / (q11EdgeS001G021082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G021082P02LogDown = N3.frac (-51628388581) (1047883239195) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G021082P02LogY = N3.frac (-51628388581) (1047883239195) := rfl
  have hInt23 : (1047883239195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1047883239195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-51628388581 : Int) * 1047883239195 = (-51628388581 : Int) * 1047883239195 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G021082P02LogDown = q11EdgeS001G021082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G021082P02LogH0 : Rat := ((532548866688388960400042324819040678969447828467287092263286416744139667962826422016339350716949794055271278334596454372 : Rat) / 532117674427435515891912543841747149027660548246085891059728710000154038808119172933580146227165713421757447244794921875)
def q11EdgeS001G021082P02LogH1 : Rat := ((161768447400174910397678184010829291265111064518436028509823567192383657853054076470363243960377 : Rat) / 484598311468684251174081757545271025694536782220687249475202572660018111934343146478285166796875)
def q11EdgeS001G021082P02LogH2 : Rat := ((88417839025480462817638807064532370588876980000685424136730266762732832 : Rat) / 441322539663779306879906335857831107355475801633100871913191958421671875)
def q11EdgeS001G021082P02LogH3 : Rat := ((402671720669782130992459435495237104181961533159 : Rat) / 2813379774219703427745454776464943137344338268125)
def q11EdgeS001G021082P02LogH4 : Rat := ((40749634772427939419092 : Rat) / 366019760995268528082675)
def q11EdgeS001G021082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G021082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G021082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G021082P02LogP1 : Rat := ((2665490507470731193561 : Rat) / 1098059282985805584248025)
def q11EdgeS001G021082P02LogP2 : Rat := ((7104839645416576104792837907445363647860721 : Rat) / 1205734188951301469033766332770689916004716400625)
def q11EdgeS001G021082P02LogP3 : Rat := ((18937882631959599314114803536748486225351804362028705100620017481 : Rat) / 1323967618991337920639719007573493322066427404899302615739575875265015625)
def q11EdgeS001G021082P02LogP4 : Rat := ((50478746387083138874157194204837694103328136308228527191667874909137702296959814639841 : Rat) / 1453794934406052753522245272635813077083610346662061748425607717980054335803029439434855500390625)
def q11EdgeS001G021082P02LogP5 : Rat := ((134550619323792574625083331254320620914169144501127830482788204857652995198617315910528794296452675273263801 : Rat) / 1596353023282306547675737631525241447082981644738257673179186130000462116424357518800740438681497140265272341734384765625)
def q11EdgeS001G021082P02LogP6 : Rat := ((358643398581877040528909332920782656391495797581168943273031370493442715541846607620346293922795764541465709571972127876745585361 : Rat) / 1752890256137592535827634494191085648224372100782162125207362934339761170149203541250596919239275957912121362756832214430732700566327031494140625)
theorem q11EdgeS001G021082P02LogH6_exact : hsum (q11EdgeS001G021082P02LogY ^ 2) 6 0 = q11EdgeS001G021082P02LogH6 := by
  have hBridge1 : q11EdgeS001G021082P02LogY = N3.frac (-51628388581) (1047883239195) := rfl
  have hInt2 : (1047883239195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047883239195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098059282985805584248025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51628388581 : Int) * (-51628388581 : Int) * (1098059282985805584248025 : Int) = (2665490507470731193561 : Int) * 1047883239195 * 1047883239195 := rfl
  have hBridge6 : (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogY) = N3.frac (2665490507470731193561) (1098059282985805584248025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P02LogY ^ 2) = (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogY) := pow_two q11EdgeS001G021082P02LogY
  have hBridge8 : (q11EdgeS001G021082P02LogY ^ 2) = N3.frac (2665490507470731193561) (1098059282985805584248025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G021082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G021082P02LogH5_exact : hsum (q11EdgeS001G021082P02LogY ^ 2) 5 1 = q11EdgeS001G021082P02LogH5 := by
  have hBridge1 : q11EdgeS001G021082P02LogY = N3.frac (-51628388581) (1047883239195) := rfl
  have hInt2 : (1047883239195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047883239195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098059282985805584248025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51628388581 : Int) * (-51628388581 : Int) * (1098059282985805584248025 : Int) = (2665490507470731193561 : Int) * 1047883239195 * 1047883239195 := rfl
  have hBridge6 : (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogY) = N3.frac (2665490507470731193561) (1098059282985805584248025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P02LogY ^ 2) = (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogY) := pow_two q11EdgeS001G021082P02LogY
  have hBridge8 : (q11EdgeS001G021082P02LogY ^ 2) = N3.frac (2665490507470731193561) (1098059282985805584248025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1098059282985805584248025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2665490507470731193561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1098059282985805584248025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G021082P02LogY ^ 2) * q11EdgeS001G021082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G021082P02LogY ^ 2) * q11EdgeS001G021082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G021082P02LogY ^ 2) * q11EdgeS001G021082P02LogH6)) = q11EdgeS001G021082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P02LogY ^ 2) 5 0 q11EdgeS001G021082P02LogH6 q11EdgeS001G021082P02LogH5 q11EdgeS001G021082P02LogH6_exact hBridge32
theorem q11EdgeS001G021082P02LogH4_exact : hsum (q11EdgeS001G021082P02LogY ^ 2) 4 2 = q11EdgeS001G021082P02LogH4 := by
  have hBridge1 : q11EdgeS001G021082P02LogY = N3.frac (-51628388581) (1047883239195) := rfl
  have hInt2 : (1047883239195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047883239195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098059282985805584248025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51628388581 : Int) * (-51628388581 : Int) * (1098059282985805584248025 : Int) = (2665490507470731193561 : Int) * 1047883239195 * 1047883239195 := rfl
  have hBridge6 : (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogY) = N3.frac (2665490507470731193561) (1098059282985805584248025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P02LogY ^ 2) = (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogY) := pow_two q11EdgeS001G021082P02LogY
  have hBridge8 : (q11EdgeS001G021082P02LogY ^ 2) = N3.frac (2665490507470731193561) (1098059282985805584248025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P02LogH4 = N3.frac (40749634772427939419092) (366019760995268528082675) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1098059282985805584248025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1098059282985805584248025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2665490507470731193561 : Int) * (1 : Int) * (1098059282985805584248025 : Int) = (242317318860975563051 : Int) * 1098059282985805584248025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G021082P02LogY ^ 2) * q11EdgeS001G021082P02LogH5) = N3.frac (242317318860975563051) (1098059282985805584248025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1098059282985805584248025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (366019760995268528082675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1098059282985805584248025 + (242317318860975563051 : Int) * 9) * (366019760995268528082675 : Int) = (40749634772427939419092 : Int) * 9 * 1098059282985805584248025 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G021082P02LogY ^ 2) * q11EdgeS001G021082P02LogH5)) = N3.frac (40749634772427939419092) (366019760995268528082675) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (366019760995268528082675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (366019760995268528082675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40749634772427939419092 : Int) * 366019760995268528082675 = (40749634772427939419092 : Int) * 366019760995268528082675 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G021082P02LogY ^ 2) * q11EdgeS001G021082P02LogH5)) = q11EdgeS001G021082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P02LogY ^ 2) 4 1 q11EdgeS001G021082P02LogH5 q11EdgeS001G021082P02LogH4 q11EdgeS001G021082P02LogH5_exact hBridge32
theorem q11EdgeS001G021082P02LogH3_exact : hsum (q11EdgeS001G021082P02LogY ^ 2) 3 3 = q11EdgeS001G021082P02LogH3 := by
  have hBridge1 : q11EdgeS001G021082P02LogY = N3.frac (-51628388581) (1047883239195) := rfl
  have hInt2 : (1047883239195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047883239195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098059282985805584248025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51628388581 : Int) * (-51628388581 : Int) * (1098059282985805584248025 : Int) = (2665490507470731193561 : Int) * 1047883239195 * 1047883239195 := rfl
  have hBridge6 : (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogY) = N3.frac (2665490507470731193561) (1098059282985805584248025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P02LogY ^ 2) = (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogY) := pow_two q11EdgeS001G021082P02LogY
  have hBridge8 : (q11EdgeS001G021082P02LogY ^ 2) = N3.frac (2665490507470731193561) (1098059282985805584248025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P02LogH3 = N3.frac (402671720669782130992459435495237104181961533159) (2813379774219703427745454776464943137344338268125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P02LogH4 = N3.frac (40749634772427939419092) (366019760995268528082675) := rfl
  have hInt19 : (1098059282985805584248025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (366019760995268528082675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (401911396317100489677922110923563305334905466875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2665490507470731193561 : Int) * (40749634772427939419092 : Int) * (401911396317100489677922110923563305334905466875 : Int) = (108617764668805902076760653096256978150866612 : Int) * 1098059282985805584248025 * 366019760995268528082675 := rfl
  have hBridge23 : ((q11EdgeS001G021082P02LogY ^ 2) * q11EdgeS001G021082P02LogH4) = N3.frac (108617764668805902076760653096256978150866612) (401911396317100489677922110923563305334905466875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (401911396317100489677922110923563305334905466875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2813379774219703427745454776464943137344338268125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 401911396317100489677922110923563305334905466875 + (108617764668805902076760653096256978150866612 : Int) * 7) * (2813379774219703427745454776464943137344338268125 : Int) = (402671720669782130992459435495237104181961533159 : Int) * 7 * 401911396317100489677922110923563305334905466875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G021082P02LogY ^ 2) * q11EdgeS001G021082P02LogH4)) = N3.frac (402671720669782130992459435495237104181961533159) (2813379774219703427745454776464943137344338268125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2813379774219703427745454776464943137344338268125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2813379774219703427745454776464943137344338268125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (402671720669782130992459435495237104181961533159 : Int) * 2813379774219703427745454776464943137344338268125 = (402671720669782130992459435495237104181961533159 : Int) * 2813379774219703427745454776464943137344338268125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G021082P02LogY ^ 2) * q11EdgeS001G021082P02LogH4)) = q11EdgeS001G021082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P02LogY ^ 2) 3 2 q11EdgeS001G021082P02LogH4 q11EdgeS001G021082P02LogH3 q11EdgeS001G021082P02LogH4_exact hBridge32
theorem q11EdgeS001G021082P02LogH2_exact : hsum (q11EdgeS001G021082P02LogY ^ 2) 2 4 = q11EdgeS001G021082P02LogH2 := by
  have hBridge1 : q11EdgeS001G021082P02LogY = N3.frac (-51628388581) (1047883239195) := rfl
  have hInt2 : (1047883239195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047883239195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098059282985805584248025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51628388581 : Int) * (-51628388581 : Int) * (1098059282985805584248025 : Int) = (2665490507470731193561 : Int) * 1047883239195 * 1047883239195 := rfl
  have hBridge6 : (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogY) = N3.frac (2665490507470731193561) (1098059282985805584248025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P02LogY ^ 2) = (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogY) := pow_two q11EdgeS001G021082P02LogY
  have hBridge8 : (q11EdgeS001G021082P02LogY ^ 2) = N3.frac (2665490507470731193561) (1098059282985805584248025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P02LogH2 = N3.frac (88417839025480462817638807064532370588876980000685424136730266762732832) (441322539663779306879906335857831107355475801633100871913191958421671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P02LogH3 = N3.frac (402671720669782130992459435495237104181961533159) (2813379774219703427745454776464943137344338268125) := rfl
  have hInt19 : (1098059282985805584248025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2813379774219703427745454776464943137344338268125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (441322539663779306879906335857831107355475801633100871913191958421671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2665490507470731193561 : Int) * (402671720669782130992459435495237104181961533159 : Int) * (441322539663779306879906335857831107355475801633100871913191958421671875 : Int) = (153331092724601441657539892966149117781819674065249754091875078398457 : Int) * 1098059282985805584248025 * 2813379774219703427745454776464943137344338268125 := rfl
  have hBridge23 : ((q11EdgeS001G021082P02LogY ^ 2) * q11EdgeS001G021082P02LogH3) = N3.frac (153331092724601441657539892966149117781819674065249754091875078398457) (441322539663779306879906335857831107355475801633100871913191958421671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (441322539663779306879906335857831107355475801633100871913191958421671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (441322539663779306879906335857831107355475801633100871913191958421671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 441322539663779306879906335857831107355475801633100871913191958421671875 + (153331092724601441657539892966149117781819674065249754091875078398457 : Int) * 5) * (441322539663779306879906335857831107355475801633100871913191958421671875 : Int) = (88417839025480462817638807064532370588876980000685424136730266762732832 : Int) * 5 * 441322539663779306879906335857831107355475801633100871913191958421671875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G021082P02LogY ^ 2) * q11EdgeS001G021082P02LogH3)) = N3.frac (88417839025480462817638807064532370588876980000685424136730266762732832) (441322539663779306879906335857831107355475801633100871913191958421671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (441322539663779306879906335857831107355475801633100871913191958421671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (441322539663779306879906335857831107355475801633100871913191958421671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (88417839025480462817638807064532370588876980000685424136730266762732832 : Int) * 441322539663779306879906335857831107355475801633100871913191958421671875 = (88417839025480462817638807064532370588876980000685424136730266762732832 : Int) * 441322539663779306879906335857831107355475801633100871913191958421671875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G021082P02LogY ^ 2) * q11EdgeS001G021082P02LogH3)) = q11EdgeS001G021082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P02LogY ^ 2) 2 3 q11EdgeS001G021082P02LogH3 q11EdgeS001G021082P02LogH2 q11EdgeS001G021082P02LogH3_exact hBridge32
theorem q11EdgeS001G021082P02LogH1_exact : hsum (q11EdgeS001G021082P02LogY ^ 2) 1 5 = q11EdgeS001G021082P02LogH1 := by
  have hBridge1 : q11EdgeS001G021082P02LogY = N3.frac (-51628388581) (1047883239195) := rfl
  have hInt2 : (1047883239195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047883239195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098059282985805584248025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51628388581 : Int) * (-51628388581 : Int) * (1098059282985805584248025 : Int) = (2665490507470731193561 : Int) * 1047883239195 * 1047883239195 := rfl
  have hBridge6 : (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogY) = N3.frac (2665490507470731193561) (1098059282985805584248025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P02LogY ^ 2) = (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogY) := pow_two q11EdgeS001G021082P02LogY
  have hBridge8 : (q11EdgeS001G021082P02LogY ^ 2) = N3.frac (2665490507470731193561) (1098059282985805584248025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P02LogH1 = N3.frac (161768447400174910397678184010829291265111064518436028509823567192383657853054076470363243960377) (484598311468684251174081757545271025694536782220687249475202572660018111934343146478285166796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P02LogH2 = N3.frac (88417839025480462817638807064532370588876980000685424136730266762732832) (441322539663779306879906335857831107355475801633100871913191958421671875) := rfl
  have hInt19 : (1098059282985805584248025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (441322539663779306879906335857831107355475801633100871913191958421671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (484598311468684251174081757545271025694536782220687249475202572660018111934343146478285166796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2665490507470731193561 : Int) * (88417839025480462817638807064532370588876980000685424136730266762732832 : Int) * (484598311468684251174081757545271025694536782220687249475202572660018111934343146478285166796875 : Int) = (235676910613493339650931495738949366932137111540278684756042972377620541606360977601521694752 : Int) * 1098059282985805584248025 * 441322539663779306879906335857831107355475801633100871913191958421671875 := rfl
  have hBridge23 : ((q11EdgeS001G021082P02LogY ^ 2) * q11EdgeS001G021082P02LogH2) = N3.frac (235676910613493339650931495738949366932137111540278684756042972377620541606360977601521694752) (484598311468684251174081757545271025694536782220687249475202572660018111934343146478285166796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (484598311468684251174081757545271025694536782220687249475202572660018111934343146478285166796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (484598311468684251174081757545271025694536782220687249475202572660018111934343146478285166796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 484598311468684251174081757545271025694536782220687249475202572660018111934343146478285166796875 + (235676910613493339650931495738949366932137111540278684756042972377620541606360977601521694752 : Int) * 3) * (484598311468684251174081757545271025694536782220687249475202572660018111934343146478285166796875 : Int) = (161768447400174910397678184010829291265111064518436028509823567192383657853054076470363243960377 : Int) * 3 * 484598311468684251174081757545271025694536782220687249475202572660018111934343146478285166796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G021082P02LogY ^ 2) * q11EdgeS001G021082P02LogH2)) = N3.frac (161768447400174910397678184010829291265111064518436028509823567192383657853054076470363243960377) (484598311468684251174081757545271025694536782220687249475202572660018111934343146478285166796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (484598311468684251174081757545271025694536782220687249475202572660018111934343146478285166796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (484598311468684251174081757545271025694536782220687249475202572660018111934343146478285166796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (161768447400174910397678184010829291265111064518436028509823567192383657853054076470363243960377 : Int) * 484598311468684251174081757545271025694536782220687249475202572660018111934343146478285166796875 = (161768447400174910397678184010829291265111064518436028509823567192383657853054076470363243960377 : Int) * 484598311468684251174081757545271025694536782220687249475202572660018111934343146478285166796875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G021082P02LogY ^ 2) * q11EdgeS001G021082P02LogH2)) = q11EdgeS001G021082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P02LogY ^ 2) 1 4 q11EdgeS001G021082P02LogH2 q11EdgeS001G021082P02LogH1 q11EdgeS001G021082P02LogH2_exact hBridge32
theorem q11EdgeS001G021082P02LogH0_exact : hsum (q11EdgeS001G021082P02LogY ^ 2) 0 6 = q11EdgeS001G021082P02LogH0 := by
  have hBridge1 : q11EdgeS001G021082P02LogY = N3.frac (-51628388581) (1047883239195) := rfl
  have hInt2 : (1047883239195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047883239195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098059282985805584248025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51628388581 : Int) * (-51628388581 : Int) * (1098059282985805584248025 : Int) = (2665490507470731193561 : Int) * 1047883239195 * 1047883239195 := rfl
  have hBridge6 : (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogY) = N3.frac (2665490507470731193561) (1098059282985805584248025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P02LogY ^ 2) = (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogY) := pow_two q11EdgeS001G021082P02LogY
  have hBridge8 : (q11EdgeS001G021082P02LogY ^ 2) = N3.frac (2665490507470731193561) (1098059282985805584248025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P02LogH0 = N3.frac (532548866688388960400042324819040678969447828467287092263286416744139667962826422016339350716949794055271278334596454372) (532117674427435515891912543841747149027660548246085891059728710000154038808119172933580146227165713421757447244794921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P02LogH1 = N3.frac (161768447400174910397678184010829291265111064518436028509823567192383657853054076470363243960377) (484598311468684251174081757545271025694536782220687249475202572660018111934343146478285166796875) := rfl
  have hInt19 : (1098059282985805584248025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (484598311468684251174081757545271025694536782220687249475202572660018111934343146478285166796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (532117674427435515891912543841747149027660548246085891059728710000154038808119172933580146227165713421757447244794921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2665490507470731193561 : Int) * (161768447400174910397678184010829291265111064518436028509823567192383657853054076470363243960377 : Int) * (532117674427435515891912543841747149027660548246085891059728710000154038808119172933580146227165713421757447244794921875 : Int) = (431192260953444508129780977293529941787280221201201203557706743985629154707249082759204489784080633513831089801532497 : Int) * 1098059282985805584248025 * 484598311468684251174081757545271025694536782220687249475202572660018111934343146478285166796875 := rfl
  have hBridge23 : ((q11EdgeS001G021082P02LogY ^ 2) * q11EdgeS001G021082P02LogH1) = N3.frac (431192260953444508129780977293529941787280221201201203557706743985629154707249082759204489784080633513831089801532497) (532117674427435515891912543841747149027660548246085891059728710000154038808119172933580146227165713421757447244794921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (532117674427435515891912543841747149027660548246085891059728710000154038808119172933580146227165713421757447244794921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (532117674427435515891912543841747149027660548246085891059728710000154038808119172933580146227165713421757447244794921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 532117674427435515891912543841747149027660548246085891059728710000154038808119172933580146227165713421757447244794921875 + (431192260953444508129780977293529941787280221201201203557706743985629154707249082759204489784080633513831089801532497 : Int) * 1) * (532117674427435515891912543841747149027660548246085891059728710000154038808119172933580146227165713421757447244794921875 : Int) = (532548866688388960400042324819040678969447828467287092263286416744139667962826422016339350716949794055271278334596454372 : Int) * 1 * 532117674427435515891912543841747149027660548246085891059728710000154038808119172933580146227165713421757447244794921875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G021082P02LogY ^ 2) * q11EdgeS001G021082P02LogH1)) = N3.frac (532548866688388960400042324819040678969447828467287092263286416744139667962826422016339350716949794055271278334596454372) (532117674427435515891912543841747149027660548246085891059728710000154038808119172933580146227165713421757447244794921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (532117674427435515891912543841747149027660548246085891059728710000154038808119172933580146227165713421757447244794921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (532117674427435515891912543841747149027660548246085891059728710000154038808119172933580146227165713421757447244794921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (532548866688388960400042324819040678969447828467287092263286416744139667962826422016339350716949794055271278334596454372 : Int) * 532117674427435515891912543841747149027660548246085891059728710000154038808119172933580146227165713421757447244794921875 = (532548866688388960400042324819040678969447828467287092263286416744139667962826422016339350716949794055271278334596454372 : Int) * 532117674427435515891912543841747149027660548246085891059728710000154038808119172933580146227165713421757447244794921875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G021082P02LogY ^ 2) * q11EdgeS001G021082P02LogH1)) = q11EdgeS001G021082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P02LogY ^ 2) 0 5 q11EdgeS001G021082P02LogH1 q11EdgeS001G021082P02LogH0 q11EdgeS001G021082P02LogH1_exact hBridge32
theorem q11EdgeS001G021082P02LogP0_exact : (q11EdgeS001G021082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G021082P02LogP0 := by
  have hBridge1 : q11EdgeS001G021082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G021082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G021082P02LogP1_exact : (q11EdgeS001G021082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G021082P02LogP1 := by
  have hBridge1 : q11EdgeS001G021082P02LogP1 = N3.frac (2665490507470731193561) (1098059282985805584248025) := rfl
  have hBridge2 : q11EdgeS001G021082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G021082P02LogY = N3.frac (-51628388581) (1047883239195) := rfl
  have hInt4 : (1047883239195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047883239195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098059282985805584248025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51628388581 : Int) * (-51628388581 : Int) * (1098059282985805584248025 : Int) = (2665490507470731193561 : Int) * 1047883239195 * 1047883239195 := rfl
  have hBridge8 : (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogY) = N3.frac (2665490507470731193561) (1098059282985805584248025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P02LogY ^ 2) = (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogY) := pow_two q11EdgeS001G021082P02LogY
  have hBridge10 : (q11EdgeS001G021082P02LogY ^ 2) = N3.frac (2665490507470731193561) (1098059282985805584248025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098059282985805584248025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1098059282985805584248025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2665490507470731193561 : Int) * (1098059282985805584248025 : Int) = (2665490507470731193561 : Int) * 1 * 1098059282985805584248025 := rfl
  have hBridge15 : (q11EdgeS001G021082P02LogP0 * (q11EdgeS001G021082P02LogY ^ 2)) = N3.frac (2665490507470731193561) (1098059282985805584248025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1098059282985805584248025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1098059282985805584248025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2665490507470731193561 : Int) * 1098059282985805584248025 = (2665490507470731193561 : Int) * 1098059282985805584248025 := rfl
  have hBridge19 : (q11EdgeS001G021082P02LogP0 * (q11EdgeS001G021082P02LogY ^ 2)) = q11EdgeS001G021082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P02LogY ^ 2) 0 q11EdgeS001G021082P02LogP0 q11EdgeS001G021082P02LogP1 q11EdgeS001G021082P02LogP0_exact hBridge19
theorem q11EdgeS001G021082P02LogP2_exact : (q11EdgeS001G021082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G021082P02LogP2 := by
  have hBridge1 : q11EdgeS001G021082P02LogP2 = N3.frac (7104839645416576104792837907445363647860721) (1205734188951301469033766332770689916004716400625) := rfl
  have hBridge2 : q11EdgeS001G021082P02LogP1 = N3.frac (2665490507470731193561) (1098059282985805584248025) := rfl
  have hBridge3 : q11EdgeS001G021082P02LogY = N3.frac (-51628388581) (1047883239195) := rfl
  have hInt4 : (1047883239195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047883239195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098059282985805584248025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51628388581 : Int) * (-51628388581 : Int) * (1098059282985805584248025 : Int) = (2665490507470731193561 : Int) * 1047883239195 * 1047883239195 := rfl
  have hBridge8 : (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogY) = N3.frac (2665490507470731193561) (1098059282985805584248025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P02LogY ^ 2) = (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogY) := pow_two q11EdgeS001G021082P02LogY
  have hBridge10 : (q11EdgeS001G021082P02LogY ^ 2) = N3.frac (2665490507470731193561) (1098059282985805584248025) := hBridge9.trans hBridge8
  have hInt11 : (1098059282985805584248025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098059282985805584248025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1205734188951301469033766332770689916004716400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2665490507470731193561 : Int) * (2665490507470731193561 : Int) * (1205734188951301469033766332770689916004716400625 : Int) = (7104839645416576104792837907445363647860721 : Int) * 1098059282985805584248025 * 1098059282985805584248025 := rfl
  have hBridge15 : (q11EdgeS001G021082P02LogP1 * (q11EdgeS001G021082P02LogY ^ 2)) = N3.frac (7104839645416576104792837907445363647860721) (1205734188951301469033766332770689916004716400625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1205734188951301469033766332770689916004716400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1205734188951301469033766332770689916004716400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7104839645416576104792837907445363647860721 : Int) * 1205734188951301469033766332770689916004716400625 = (7104839645416576104792837907445363647860721 : Int) * 1205734188951301469033766332770689916004716400625 := rfl
  have hBridge19 : (q11EdgeS001G021082P02LogP1 * (q11EdgeS001G021082P02LogY ^ 2)) = q11EdgeS001G021082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P02LogY ^ 2) 1 q11EdgeS001G021082P02LogP1 q11EdgeS001G021082P02LogP2 q11EdgeS001G021082P02LogP1_exact hBridge19
theorem q11EdgeS001G021082P02LogP3_exact : (q11EdgeS001G021082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G021082P02LogP3 := by
  have hBridge1 : q11EdgeS001G021082P02LogP3 = N3.frac (18937882631959599314114803536748486225351804362028705100620017481) (1323967618991337920639719007573493322066427404899302615739575875265015625) := rfl
  have hBridge2 : q11EdgeS001G021082P02LogP2 = N3.frac (7104839645416576104792837907445363647860721) (1205734188951301469033766332770689916004716400625) := rfl
  have hBridge3 : q11EdgeS001G021082P02LogY = N3.frac (-51628388581) (1047883239195) := rfl
  have hInt4 : (1047883239195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047883239195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098059282985805584248025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51628388581 : Int) * (-51628388581 : Int) * (1098059282985805584248025 : Int) = (2665490507470731193561 : Int) * 1047883239195 * 1047883239195 := rfl
  have hBridge8 : (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogY) = N3.frac (2665490507470731193561) (1098059282985805584248025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P02LogY ^ 2) = (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogY) := pow_two q11EdgeS001G021082P02LogY
  have hBridge10 : (q11EdgeS001G021082P02LogY ^ 2) = N3.frac (2665490507470731193561) (1098059282985805584248025) := hBridge9.trans hBridge8
  have hInt11 : (1205734188951301469033766332770689916004716400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098059282985805584248025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1323967618991337920639719007573493322066427404899302615739575875265015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7104839645416576104792837907445363647860721 : Int) * (2665490507470731193561 : Int) * (1323967618991337920639719007573493322066427404899302615739575875265015625 : Int) = (18937882631959599314114803536748486225351804362028705100620017481 : Int) * 1205734188951301469033766332770689916004716400625 * 1098059282985805584248025 := rfl
  have hBridge15 : (q11EdgeS001G021082P02LogP2 * (q11EdgeS001G021082P02LogY ^ 2)) = N3.frac (18937882631959599314114803536748486225351804362028705100620017481) (1323967618991337920639719007573493322066427404899302615739575875265015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1323967618991337920639719007573493322066427404899302615739575875265015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1323967618991337920639719007573493322066427404899302615739575875265015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18937882631959599314114803536748486225351804362028705100620017481 : Int) * 1323967618991337920639719007573493322066427404899302615739575875265015625 = (18937882631959599314114803536748486225351804362028705100620017481 : Int) * 1323967618991337920639719007573493322066427404899302615739575875265015625 := rfl
  have hBridge19 : (q11EdgeS001G021082P02LogP2 * (q11EdgeS001G021082P02LogY ^ 2)) = q11EdgeS001G021082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P02LogY ^ 2) 2 q11EdgeS001G021082P02LogP2 q11EdgeS001G021082P02LogP3 q11EdgeS001G021082P02LogP2_exact hBridge19
theorem q11EdgeS001G021082P02LogP4_exact : (q11EdgeS001G021082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G021082P02LogP4 := by
  have hBridge1 : q11EdgeS001G021082P02LogP4 = N3.frac (50478746387083138874157194204837694103328136308228527191667874909137702296959814639841) (1453794934406052753522245272635813077083610346662061748425607717980054335803029439434855500390625) := rfl
  have hBridge2 : q11EdgeS001G021082P02LogP3 = N3.frac (18937882631959599314114803536748486225351804362028705100620017481) (1323967618991337920639719007573493322066427404899302615739575875265015625) := rfl
  have hBridge3 : q11EdgeS001G021082P02LogY = N3.frac (-51628388581) (1047883239195) := rfl
  have hInt4 : (1047883239195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047883239195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098059282985805584248025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51628388581 : Int) * (-51628388581 : Int) * (1098059282985805584248025 : Int) = (2665490507470731193561 : Int) * 1047883239195 * 1047883239195 := rfl
  have hBridge8 : (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogY) = N3.frac (2665490507470731193561) (1098059282985805584248025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P02LogY ^ 2) = (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogY) := pow_two q11EdgeS001G021082P02LogY
  have hBridge10 : (q11EdgeS001G021082P02LogY ^ 2) = N3.frac (2665490507470731193561) (1098059282985805584248025) := hBridge9.trans hBridge8
  have hInt11 : (1323967618991337920639719007573493322066427404899302615739575875265015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098059282985805584248025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1453794934406052753522245272635813077083610346662061748425607717980054335803029439434855500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18937882631959599314114803536748486225351804362028705100620017481 : Int) * (2665490507470731193561 : Int) * (1453794934406052753522245272635813077083610346662061748425607717980054335803029439434855500390625 : Int) = (50478746387083138874157194204837694103328136308228527191667874909137702296959814639841 : Int) * 1323967618991337920639719007573493322066427404899302615739575875265015625 * 1098059282985805584248025 := rfl
  have hBridge15 : (q11EdgeS001G021082P02LogP3 * (q11EdgeS001G021082P02LogY ^ 2)) = N3.frac (50478746387083138874157194204837694103328136308228527191667874909137702296959814639841) (1453794934406052753522245272635813077083610346662061748425607717980054335803029439434855500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1453794934406052753522245272635813077083610346662061748425607717980054335803029439434855500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1453794934406052753522245272635813077083610346662061748425607717980054335803029439434855500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50478746387083138874157194204837694103328136308228527191667874909137702296959814639841 : Int) * 1453794934406052753522245272635813077083610346662061748425607717980054335803029439434855500390625 = (50478746387083138874157194204837694103328136308228527191667874909137702296959814639841 : Int) * 1453794934406052753522245272635813077083610346662061748425607717980054335803029439434855500390625 := rfl
  have hBridge19 : (q11EdgeS001G021082P02LogP3 * (q11EdgeS001G021082P02LogY ^ 2)) = q11EdgeS001G021082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P02LogY ^ 2) 3 q11EdgeS001G021082P02LogP3 q11EdgeS001G021082P02LogP4 q11EdgeS001G021082P02LogP3_exact hBridge19
theorem q11EdgeS001G021082P02LogP5_exact : (q11EdgeS001G021082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G021082P02LogP5 := by
  have hBridge1 : q11EdgeS001G021082P02LogP5 = N3.frac (134550619323792574625083331254320620914169144501127830482788204857652995198617315910528794296452675273263801) (1596353023282306547675737631525241447082981644738257673179186130000462116424357518800740438681497140265272341734384765625) := rfl
  have hBridge2 : q11EdgeS001G021082P02LogP4 = N3.frac (50478746387083138874157194204837694103328136308228527191667874909137702296959814639841) (1453794934406052753522245272635813077083610346662061748425607717980054335803029439434855500390625) := rfl
  have hBridge3 : q11EdgeS001G021082P02LogY = N3.frac (-51628388581) (1047883239195) := rfl
  have hInt4 : (1047883239195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047883239195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098059282985805584248025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51628388581 : Int) * (-51628388581 : Int) * (1098059282985805584248025 : Int) = (2665490507470731193561 : Int) * 1047883239195 * 1047883239195 := rfl
  have hBridge8 : (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogY) = N3.frac (2665490507470731193561) (1098059282985805584248025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P02LogY ^ 2) = (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogY) := pow_two q11EdgeS001G021082P02LogY
  have hBridge10 : (q11EdgeS001G021082P02LogY ^ 2) = N3.frac (2665490507470731193561) (1098059282985805584248025) := hBridge9.trans hBridge8
  have hInt11 : (1453794934406052753522245272635813077083610346662061748425607717980054335803029439434855500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098059282985805584248025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1596353023282306547675737631525241447082981644738257673179186130000462116424357518800740438681497140265272341734384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50478746387083138874157194204837694103328136308228527191667874909137702296959814639841 : Int) * (2665490507470731193561 : Int) * (1596353023282306547675737631525241447082981644738257673179186130000462116424357518800740438681497140265272341734384765625 : Int) = (134550619323792574625083331254320620914169144501127830482788204857652995198617315910528794296452675273263801 : Int) * 1453794934406052753522245272635813077083610346662061748425607717980054335803029439434855500390625 * 1098059282985805584248025 := rfl
  have hBridge15 : (q11EdgeS001G021082P02LogP4 * (q11EdgeS001G021082P02LogY ^ 2)) = N3.frac (134550619323792574625083331254320620914169144501127830482788204857652995198617315910528794296452675273263801) (1596353023282306547675737631525241447082981644738257673179186130000462116424357518800740438681497140265272341734384765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1596353023282306547675737631525241447082981644738257673179186130000462116424357518800740438681497140265272341734384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1596353023282306547675737631525241447082981644738257673179186130000462116424357518800740438681497140265272341734384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (134550619323792574625083331254320620914169144501127830482788204857652995198617315910528794296452675273263801 : Int) * 1596353023282306547675737631525241447082981644738257673179186130000462116424357518800740438681497140265272341734384765625 = (134550619323792574625083331254320620914169144501127830482788204857652995198617315910528794296452675273263801 : Int) * 1596353023282306547675737631525241447082981644738257673179186130000462116424357518800740438681497140265272341734384765625 := rfl
  have hBridge19 : (q11EdgeS001G021082P02LogP4 * (q11EdgeS001G021082P02LogY ^ 2)) = q11EdgeS001G021082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P02LogY ^ 2) 4 q11EdgeS001G021082P02LogP4 q11EdgeS001G021082P02LogP5 q11EdgeS001G021082P02LogP4_exact hBridge19
theorem q11EdgeS001G021082P02LogP6_exact : (q11EdgeS001G021082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G021082P02LogP6 := by
  have hBridge1 : q11EdgeS001G021082P02LogP6 = N3.frac (358643398581877040528909332920782656391495797581168943273031370493442715541846607620346293922795764541465709571972127876745585361) (1752890256137592535827634494191085648224372100782162125207362934339761170149203541250596919239275957912121362756832214430732700566327031494140625) := rfl
  have hBridge2 : q11EdgeS001G021082P02LogP5 = N3.frac (134550619323792574625083331254320620914169144501127830482788204857652995198617315910528794296452675273263801) (1596353023282306547675737631525241447082981644738257673179186130000462116424357518800740438681497140265272341734384765625) := rfl
  have hBridge3 : q11EdgeS001G021082P02LogY = N3.frac (-51628388581) (1047883239195) := rfl
  have hInt4 : (1047883239195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047883239195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098059282985805584248025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51628388581 : Int) * (-51628388581 : Int) * (1098059282985805584248025 : Int) = (2665490507470731193561 : Int) * 1047883239195 * 1047883239195 := rfl
  have hBridge8 : (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogY) = N3.frac (2665490507470731193561) (1098059282985805584248025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P02LogY ^ 2) = (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogY) := pow_two q11EdgeS001G021082P02LogY
  have hBridge10 : (q11EdgeS001G021082P02LogY ^ 2) = N3.frac (2665490507470731193561) (1098059282985805584248025) := hBridge9.trans hBridge8
  have hInt11 : (1596353023282306547675737631525241447082981644738257673179186130000462116424357518800740438681497140265272341734384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098059282985805584248025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1752890256137592535827634494191085648224372100782162125207362934339761170149203541250596919239275957912121362756832214430732700566327031494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (134550619323792574625083331254320620914169144501127830482788204857652995198617315910528794296452675273263801 : Int) * (2665490507470731193561 : Int) * (1752890256137592535827634494191085648224372100782162125207362934339761170149203541250596919239275957912121362756832214430732700566327031494140625 : Int) = (358643398581877040528909332920782656391495797581168943273031370493442715541846607620346293922795764541465709571972127876745585361 : Int) * 1596353023282306547675737631525241447082981644738257673179186130000462116424357518800740438681497140265272341734384765625 * 1098059282985805584248025 := rfl
  have hBridge15 : (q11EdgeS001G021082P02LogP5 * (q11EdgeS001G021082P02LogY ^ 2)) = N3.frac (358643398581877040528909332920782656391495797581168943273031370493442715541846607620346293922795764541465709571972127876745585361) (1752890256137592535827634494191085648224372100782162125207362934339761170149203541250596919239275957912121362756832214430732700566327031494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1752890256137592535827634494191085648224372100782162125207362934339761170149203541250596919239275957912121362756832214430732700566327031494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1752890256137592535827634494191085648224372100782162125207362934339761170149203541250596919239275957912121362756832214430732700566327031494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (358643398581877040528909332920782656391495797581168943273031370493442715541846607620346293922795764541465709571972127876745585361 : Int) * 1752890256137592535827634494191085648224372100782162125207362934339761170149203541250596919239275957912121362756832214430732700566327031494140625 = (358643398581877040528909332920782656391495797581168943273031370493442715541846607620346293922795764541465709571972127876745585361 : Int) * 1752890256137592535827634494191085648224372100782162125207362934339761170149203541250596919239275957912121362756832214430732700566327031494140625 := rfl
  have hBridge19 : (q11EdgeS001G021082P02LogP5 * (q11EdgeS001G021082P02LogY ^ 2)) = q11EdgeS001G021082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P02LogY ^ 2) 5 q11EdgeS001G021082P02LogP5 q11EdgeS001G021082P02LogP6 q11EdgeS001G021082P02LogP5_exact hBridge19
def q11EdgeS001G021082P02LogPositive : QI := ⟨((353953704217 : Rat) / 274877906944), ((707907408435 : Rat) / 549755813888)⟩
theorem q11EdgeS001G021082P02LogPositive_exact : logPos q11EdgeS001G021082P02LogArgument q11EdgeS001G021082P02LogK = q11EdgeS001G021082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G021082P02LogArgument q11EdgeS001G021082P02LogK q11EdgeS001G021082P02LogDown q11EdgeS001G021082P02LogUp q11EdgeS001G021082P02LogY q11EdgeS001G021082P02LogH0 q11EdgeS001G021082P02LogP6 q11EdgeS001G021082P02LogPositive
    q11EdgeS001G021082P02LogDown_exact q11EdgeS001G021082P02LogUp_exact q11EdgeS001G021082P02LogY_exact q11EdgeS001G021082P02LogH0_exact q11EdgeS001G021082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P02LogDown = N3.frac (498127425307) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G021082P02LogUp = N3.frac (996254850615) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G021082P02LogY = N3.frac (-51628388581) (1047883239195) := rfl
  have hBridge7 : q11EdgeS001G021082P02LogH0 = N3.frac (532548866688388960400042324819040678969447828467287092263286416744139667962826422016339350716949794055271278334596454372) (532117674427435515891912543841747149027660548246085891059728710000154038808119172933580146227165713421757447244794921875) := rfl
  have hBridge8 : q11EdgeS001G021082P02LogP6 = N3.frac (358643398581877040528909332920782656391495797581168943273031370493442715541846607620346293922795764541465709571972127876745585361) (1752890256137592535827634494191085648224372100782162125207362934339761170149203541250596919239275957912121362756832214430732700566327031494140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (498127425307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 498127425306 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G021082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1047883239195 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1047883239194 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-51628388581 : Int) * 1 < (0 : Int) * 1047883239195 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51628388580 rfl
  have hBridge16 : q11EdgeS001G021082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G021082P02LogY) = N3.frac (51628388581) (1047883239195) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-51628388581) (1047883239195))
  have hInt18 : (1047883239195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (532117674427435515891912543841747149027660548246085891059728710000154038808119172933580146227165713421757447244794921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (557597192311931545369803215944542451991261329949018059503856411852900203135213655999224334216664166084434281008490030837861962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-51628388581 : Int) * (532548866688388960400042324819040678969447828467287092263286416744139667962826422016339350716949794055271278334596454372 : Int) * (557597192311931545369803215944542451991261329949018059503856411852900203135213655999224334216664166084434281008490030837861962890625 : Int) = (-27494639827759311888404006354604052681480727115115731646254549883765547632121119178913461529975924910553469349227152282142452326132 : Int) * 1047883239195 * 532117674427435515891912543841747149027660548246085891059728710000154038808119172933580146227165713421757447244794921875 := rfl
  have hBridge22 : (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogH0) = N3.frac (-27494639827759311888404006354604052681480727115115731646254549883765547632121119178913461529975924910553469349227152282142452326132) (557597192311931545369803215944542451991261329949018059503856411852900203135213655999224334216664166084434281008490030837861962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (557597192311931545369803215944542451991261329949018059503856411852900203135213655999224334216664166084434281008490030837861962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (557597192311931545369803215944542451991261329949018059503856411852900203135213655999224334216664166084434281008490030837861962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-27494639827759311888404006354604052681480727115115731646254549883765547632121119178913461529975924910553469349227152282142452326132 : Int) * (557597192311931545369803215944542451991261329949018059503856411852900203135213655999224334216664166084434281008490030837861962890625 : Int) = (-54989279655518623776808012709208105362961454230231463292509099767531095264242238357826923059951849821106938698454304564284904652264 : Int) * 1 * 557597192311931545369803215944542451991261329949018059503856411852900203135213655999224334216664166084434281008490030837861962890625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogH0)) = N3.frac (-54989279655518623776808012709208105362961454230231463292509099767531095264242238357826923059951849821106938698454304564284904652264) (557597192311931545369803215944542451991261329949018059503856411852900203135213655999224334216664166084434281008490030837861962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1047883239195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1752890256137592535827634494191085648224372100782162125207362934339761170149203541250596919239275957912121362756832214430732700566327031494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1836824319554813696052115723967470240355031337112599040837936632699929033658630948255040300959740306043440222759586975974801005226652780705768858787841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51628388581 : Int) * (358643398581877040528909332920782656391495797581168943273031370493442715541846607620346293922795764541465709571972127876745585361 : Int) * (1836824319554813696052115723967470240355031337112599040837936632699929033658630948255040300959740306043440222759586975974801005226652780705768858787841796875 : Int) = (18516180743995612192788816804151662674825548301349110091509209573638438230458304624519874184429338545647772941068668204522043554694013162741 : Int) * 1047883239195 * 1752890256137592535827634494191085648224372100782162125207362934339761170149203541250596919239275957912121362756832214430732700566327031494140625 := rfl
  have hBridge32 : ((-q11EdgeS001G021082P02LogY) * q11EdgeS001G021082P02LogP6) = N3.frac (18516180743995612192788816804151662674825548301349110091509209573638438230458304624519874184429338545647772941068668204522043554694013162741) (1836824319554813696052115723967470240355031337112599040837936632699929033658630948255040300959740306043440222759586975974801005226652780705768858787841796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1047883239195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1047883239195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1098059282985805584248025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-51628388581 : Int) * (-51628388581 : Int) * (1098059282985805584248025 : Int) = (2665490507470731193561 : Int) * 1047883239195 * 1047883239195 := rfl
  have hBridge37 : (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogY) = N3.frac (2665490507470731193561) (1098059282985805584248025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G021082P02LogY ^ 2) = (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogY) := pow_two q11EdgeS001G021082P02LogY
  have hBridge39 : (q11EdgeS001G021082P02LogY ^ 2) = N3.frac (2665490507470731193561) (1098059282985805584248025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1098059282985805584248025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1098059282985805584248025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1098059282985805584248025 - (2665490507470731193561 : Int) * 1) * (1098059282985805584248025 : Int) = (1095393792478334853054464 : Int) * 1 * 1098059282985805584248025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G021082P02LogY ^ 2)) = N3.frac (1095393792478334853054464) (1098059282985805584248025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1836824319554813696052115723967470240355031337112599040837936632699929033658630948255040300959740306043440222759586975974801005226652780705768858787841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1098059282985805584248025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1832365509485514340125474799169675729449399894063563493582233064993583486998303461842048437337414781178916812265476000828985856110896709679395635200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1095393792478334853054464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (18516180743995612192788816804151662674825548301349110091509209573638438230458304624519874184429338545647772941068668204522043554694013162741 : Int) * 1098059282985805584248025 * (1832365509485514340125474799169675729449399894063563493582233064993583486998303461842048437337414781178916812265476000828985856110896709679395635200000000000 : Int) = (18516180743995612192788816804151662674825548301349110091509209573638438230458304624519874184429338545647772941068668204522043554694013162741 : Int) * 1836824319554813696052115723967470240355031337112599040837936632699929033658630948255040300959740306043440222759586975974801005226652780705768858787841796875 * (1095393792478334853054464 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G021082P02LogY) * q11EdgeS001G021082P02LogP6) / ((1 : Rat) - (q11EdgeS001G021082P02LogY ^ 2))) = N3.frac (18516180743995612192788816804151662674825548301349110091509209573638438230458304624519874184429338545647772941068668204522043554694013162741) (1832365509485514340125474799169675729449399894063563493582233064993583486998303461842048437337414781178916812265476000828985856110896709679395635200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1832365509485514340125474799169675729449399894063563493582233064993583486998303461842048437337414781178916812265476000828985856110896709679395635200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (916182754742757170062737399584837864724699947031781746791116532496791743499151730921024218668707390589458406132738000414492928055448354839697817600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (18516180743995612192788816804151662674825548301349110091509209573638438230458304624519874184429338545647772941068668204522043554694013162741 : Int) * (916182754742757170062737399584837864724699947031781746791116532496791743499151730921024218668707390589458406132738000414492928055448354839697817600000000000 : Int) = (18516180743995612192788816804151662674825548301349110091509209573638438230458304624519874184429338545647772941068668204522043554694013162741 : Int) * 1 * 1832365509485514340125474799169675729449399894063563493582233064993583486998303461842048437337414781178916812265476000828985856110896709679395635200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G021082P02LogY) * q11EdgeS001G021082P02LogP6) / ((1 : Rat) - (q11EdgeS001G021082P02LogY ^ 2)))) = N3.frac (18516180743995612192788816804151662674825548301349110091509209573638438230458304624519874184429338545647772941068668204522043554694013162741) (916182754742757170062737399584837864724699947031781746791116532496791743499151730921024218668707390589458406132738000414492928055448354839697817600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G021082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G021082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G021082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G021082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((996254850615 : Int) * 549755813888 - (498127425307 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G021082P02LogUp - q11EdgeS001G021082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (996254850614 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (498127425307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (996254850614 : Int) = (1 : Int) * 1099511627776 * (498127425307 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G021082P02LogUp - q11EdgeS001G021082P02LogDown) / q11EdgeS001G021082P02LogDown) = N3.frac (1) (996254850614) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (557597192311931545369803215944542451991261329949018059503856411852900203135213655999224334216664166084434281008490030837861962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (916182754742757170062737399584837864724699947031781746791116532496791743499151730921024218668707390589458406132738000414492928055448354839697817600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (183236550948551434012547479916967572944939989406356349358223306499358348699830346184204843733741478117891681226547600082898585611089670967939563520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-54989279655518623776808012709208105362961454230231463292509099767531095264242238357826923059951849821106938698454304564284904652264 : Int) * 916182754742757170062737399584837864724699947031781746791116532496791743499151730921024218668707390589458406132738000414492928055448354839697817600000000000 - (18516180743995612192788816804151662674825548301349110091509209573638438230458304624519874184429338545647772941068668204522043554694013162741 : Int) * 557597192311931545369803215944542451991261329949018059503856411852900203135213655999224334216664166084434281008490030837861962890625) * (183236550948551434012547479916967572944939989406356349358223306499358348699830346184204843733741478117891681226547600082898585611089670967939563520000000000 : Int) = (-18070474676253090111963874309439516081122704668877336780528463004438448574233639842858748174886932511235411394029475104651648879428331456159789820054504497 : Int) * 557597192311931545369803215944542451991261329949018059503856411852900203135213655999224334216664166084434281008490030837861962890625 * 916182754742757170062737399584837864724699947031781746791116532496791743499151730921024218668707390589458406132738000414492928055448354839697817600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082P02LogY) * q11EdgeS001G021082P02LogP6) / ((1 : Rat) - (q11EdgeS001G021082P02LogY ^ 2))))) = N3.frac (-18070474676253090111963874309439516081122704668877336780528463004438448574233639842858748174886932511235411394029475104651648879428331456159789820054504497) (183236550948551434012547479916967572944939989406356349358223306499358348699830346184204843733741478117891681226547600082898585611089670967939563520000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G021082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (183236550948551434012547479916967572944939989406356349358223306499358348699830346184204843733741478117891681226547600082898585611089670967939563520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (8947097214284737988893919917820682272702147920232243621006997387663981870108903622275627135436595611225179747390019535297782500541487840231424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-18070474676253090111963874309439516081122704668877336780528463004438448574233639842858748174886932511235411394029475104651648879428331456159789820054504497 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 183236550948551434012547479916967572944939989406356349358223306499358348699830346184204843733741478117891681226547600082898585611089670967939563520000000000) * (8947097214284737988893919917820682272702147920232243621006997387663981870108903622275627135436595611225179747390019535297782500541487840231424000000000000000000000 : Int) = (11520963020252993528531440501164834550798642352814164991711130019144490786600711786061001634615323891936584591644088362206310781806507793037944706149146692740461491 : Int) * 183236550948551434012547479916967572944939989406356349358223306499358348699830346184204843733741478117891681226547600082898585611089670967939563520000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082P02LogY) * q11EdgeS001G021082P02LogP6) / ((1 : Rat) - (q11EdgeS001G021082P02LogY ^ 2))))) + ((q11EdgeS001G021082P02LogK : Rat) * L2.lo)) = N3.frac (11520963020252993528531440501164834550798642352814164991711130019144490786600711786061001634615323891936584591644088362206310781806507793037944706149146692740461491) (8947097214284737988893919917820682272702147920232243621006997387663981870108903622275627135436595611225179747390019535297782500541487840231424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (557597192311931545369803215944542451991261329949018059503856411852900203135213655999224334216664166084434281008490030837861962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (916182754742757170062737399584837864724699947031781746791116532496791743499151730921024218668707390589458406132738000414492928055448354839697817600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (916182754742757170062737399584837864724699947031781746791116532496791743499151730921024218668707390589458406132738000414492928055448354839697817600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-54989279655518623776808012709208105362961454230231463292509099767531095264242238357826923059951849821106938698454304564284904652264 : Int) * 916182754742757170062737399584837864724699947031781746791116532496791743499151730921024218668707390589458406132738000414492928055448354839697817600000000000 + (18516180743995612192788816804151662674825548301349110091509209573638438230458304624519874184429338545647772941068668204522043554694013162741 : Int) * 557597192311931545369803215944542451991261329949018059503856411852900203135213655999224334216664166084434281008490030837861962890625) * (916182754742757170062737399584837864724699947031781746791116532496791743499151730921024218668707390589458406132738000414492928055448354839697817600000000000 : Int) = (-90352373381265413527457883555973194827979915041061334251545712323972059852749051937417279957825413516428688111470284227712362259805248236711839712246197003 : Int) * 557597192311931545369803215944542451991261329949018059503856411852900203135213655999224334216664166084434281008490030837861962890625 * 916182754742757170062737399584837864724699947031781746791116532496791743499151730921024218668707390589458406132738000414492928055448354839697817600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082P02LogY) * q11EdgeS001G021082P02LogP6) / ((1 : Rat) - (q11EdgeS001G021082P02LogY ^ 2))))) = N3.frac (-90352373381265413527457883555973194827979915041061334251545712323972059852749051937417279957825413516428688111470284227712362259805248236711839712246197003) (916182754742757170062737399584837864724699947031781746791116532496791743499151730921024218668707390589458406132738000414492928055448354839697817600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (916182754742757170062737399584837864724699947031781746791116532496791743499151730921024218668707390589458406132738000414492928055448354839697817600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (996254850614 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (916182754742757170062737399584837864724699947031781746791116532496791743499151730921024218668707390589458406132738000414492928055448354839697817600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-90352373381265413527457883555973194827979915041061334251545712323972059852749051937417279957825413516428688111470284227712362259805248236711839712246197003 : Int) * 996254850614 + (1 : Int) * 916182754742757170062737399584837864724699947031781746791116532496791743499151730921024218668707390589458406132738000414492928055448354839697817600000000000) * (916182754742757170062737399584837864724699947031781746791116532496791743499151730921024218668707390589458406132738000414492928055448354839697817600000000000 : Int) = (-90352373380345786632614554806678841533219939777962665135416241125425200867230416493493760219525536633166756704795945304860750644781639170787641312246197003 : Int) * 916182754742757170062737399584837864724699947031781746791116532496791743499151730921024218668707390589458406132738000414492928055448354839697817600000000000 * 996254850614 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082P02LogY) * q11EdgeS001G021082P02LogP6) / ((1 : Rat) - (q11EdgeS001G021082P02LogY ^ 2))))) + ((q11EdgeS001G021082P02LogUp - q11EdgeS001G021082P02LogDown) / q11EdgeS001G021082P02LogDown)) = N3.frac (-90352373380345786632614554806678841533219939777962665135416241125425200867230416493493760219525536633166756704795945304860750644781639170787641312246197003) (916182754742757170062737399584837864724699947031781746791116532496791743499151730921024218668707390589458406132738000414492928055448354839697817600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G021082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (916182754742757170062737399584837864724699947031781746791116532496791743499151730921024218668707390589458406132738000414492928055448354839697817600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8947097214284737988893919917820682272702147920232243621006997387663981870108903622275627135436595611225179747390019535297782500541487840231424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-90352373380345786632614554806678841533219939777962665135416241125425200867230416493493760219525536633166756704795945304860750644781639170787641312246197003 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 916182754742757170062737399584837864724699947031781746791116532496791743499151730921024218668707390589458406132738000414492928055448354839697817600000000000) * (8947097214284737988893919917820682272702147920232243621006997387663981870108903622275627135436595611225179747390019535297782500541487840231424000000000000000000000 : Int) = (11520963020261974621588444234075032336077148782165665914530226442883070918412430690219141909438638632023033309443784114155299166226678633964119448767674253206080589 : Int) * 916182754742757170062737399584837864724699947031781746791116532496791743499151730921024218668707390589458406132738000414492928055448354839697817600000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082P02LogY) * q11EdgeS001G021082P02LogP6) / ((1 : Rat) - (q11EdgeS001G021082P02LogY ^ 2))))) + ((q11EdgeS001G021082P02LogUp - q11EdgeS001G021082P02LogDown) / q11EdgeS001G021082P02LogDown)) + ((q11EdgeS001G021082P02LogK : Rat) * L2.hi)) = N3.frac (11520963020261974621588444234075032336077148782165665914530226442883070918412430690219141909438638632023033309443784114155299166226678633964119448767674253206080589) (8947097214284737988893919917820682272702147920232243621006997387663981870108903622275627135436595611225179747390019535297782500541487840231424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8947097214284737988893919917820682272702147920232243621006997387663981870108903622275627135436595611225179747390019535297782500541487840231424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1415814816868 : Int) * 8947097214284737988893919917820682272702147920232243621006997387663981870108903622275627135436595611225179747390019535297782500541487840231424000000000000000000000 ≤ (11520963020252993528531440501164834550798642352814164991711130019144490786600711786061001634615323891936584591644088362206310781806507793037944706149146692740461491 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2730900539190197901893579449735420959695970161754910763902213970073720463731296330876511484507256163128833838466253593170832039677490692670244768471736266853974016 rfl
  have hInt115 : (11520963020252993528531440501164834550798642352814164991711130019144490786600711786061001634615323891936584591644088362206310781806507793037944706149146692740461491 : Int) * 1099511627776 < ((1415814816868 : Int)+1) * 8947097214284737988893919917820682272702147920232243621006997387663981870108903622275627135436595611225179747390019535297782500541487840231424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6216196675094540087000340468085261313006177758477332857104783417590261406377607291399115650929339448096345908923765942126950460863997147561179231528263733146025983 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082P02LogY) * q11EdgeS001G021082P02LogP6) / ((1 : Rat) - (q11EdgeS001G021082P02LogY ^ 2))))) + ((q11EdgeS001G021082P02LogK : Rat) * L2.lo))) = N3.frac (1415814816868) 1099511627776 := root129_rdn_cert (1415814816868 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8947097214284737988893919917820682272702147920232243621006997387663981870108903622275627135436595611225179747390019535297782500541487840231424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1415814816870 : Int)-1) * 8947097214284737988893919917820682272702147920232243621006997387663981870108903622275627135436595611225179747390019535297782500541487840231424000000000000000000000 < (11520963020261974621588444234075032336077148782165665914530226442883070918412430690219141909438638632023033309443784114155299166226678633964119448767674253206080589 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3658619571219366242399568053595472329344145959113518785201704801725430857090141200527665017496249218995195434060777128211528773885153553953899392342855192426840063 rfl
  have hInt119 : (11520963020261974621588444234075032336077148782165665914530226442883070918412430690219141909438638632023033309443784114155299166226678633964119448767674253206080589 : Int) * 1099511627776 ≤ (1415814816870 : Int) * 8947097214284737988893919917820682272702147920232243621006997387663981870108903622275627135436595611225179747390019535297782500541487840231424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5288477643065371746494351864225209943358001961118724835805292585938551013018762421747962117940346392229984313329242407086253726656334286277524607657144807573159936 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082P02LogY) * q11EdgeS001G021082P02LogP6) / ((1 : Rat) - (q11EdgeS001G021082P02LogY ^ 2))))) + ((q11EdgeS001G021082P02LogUp - q11EdgeS001G021082P02LogDown) / q11EdgeS001G021082P02LogDown)) + ((q11EdgeS001G021082P02LogK : Rat) * L2.hi))) = N3.frac (1415814816870) 1099511627776 := root129_rup_cert (1415814816870 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G021082P02LogPositive.lo = N3.frac (353953704217) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G021082P02LogPositive.hi = N3.frac (707907408435) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1415814816868 : Int) * 274877906944 = (353953704217 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082P02LogY) * q11EdgeS001G021082P02LogP6) / ((1 : Rat) - (q11EdgeS001G021082P02LogY ^ 2))))) + ((q11EdgeS001G021082P02LogK : Rat) * L2.lo))) = q11EdgeS001G021082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1415814816870 : Int) * 549755813888 = (707907408435 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G021082P02LogY * q11EdgeS001G021082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082P02LogY) * q11EdgeS001G021082P02LogP6) / ((1 : Rat) - (q11EdgeS001G021082P02LogY ^ 2))))) + ((q11EdgeS001G021082P02LogUp - q11EdgeS001G021082P02LogDown) / q11EdgeS001G021082P02LogDown)) + ((q11EdgeS001G021082P02LogK : Rat) * L2.hi))) = q11EdgeS001G021082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G021082P02LogValue : QI := ⟨((353953704217 : Rat) / 274877906944), ((707907408435 : Rat) / 549755813888)⟩
theorem q11EdgeS001G021082P02LogValue_exact : logI q11EdgeS001G021082P02LogArgument = q11EdgeS001G021082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G021082P02LogArgument q11EdgeS001G021082P02LogK q11EdgeS001G021082P02LogPositive q11EdgeS001G021082P02LogValue q11EdgeS001G021082P02LogK_exact q11EdgeS001G021082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P02LogArgument = N3.frac (232993559115589020546982192459368723481) (64285540814811894020098475862025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64285540814811894020098475862025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64285540814811894020098475862024999999 rfl
  have hInt7 : (0 : Int) * 64285540814811894020098475862025000000 < (232993559115589020546982192459368723481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232993559115589020546982192459368723480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G021082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G021082P02LogPositive.lo = N3.frac (353953704217) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G021082P02LogPositive.hi = N3.frac (707907408435) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G021082P02LogValue.lo = N3.frac (353953704217) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G021082P02LogValue.hi = N3.frac (707907408435) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (353953704217 : Int) * 274877906944 = (353953704217 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G021082P02LogPositive.lo = q11EdgeS001G021082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (707907408435 : Int) * 549755813888 = (707907408435 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G021082P02LogPositive.hi = q11EdgeS001G021082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G021082P02AtanMagnitude : Rat := ((15239609249001959941 : Rat) / 864794226000000000)
def q11EdgeS001G021082P02AtanReduced : Rat := ((864794226000000000 : Rat) / 15239609249001959941)
def q11EdgeS001G021082P02AtanRatio : Rat := ((864794226000000000 : Rat) / 15239609249001959941)
def q11EdgeS001G021082P02AtanDown : Rat := ((62393417809 : Rat) / 1099511627776)
def q11EdgeS001G021082P02AtanUp : Rat := ((31196708905 : Rat) / 549755813888)
def q11EdgeS001G021082P02AtanIndex : Nat := 0
theorem q11EdgeS001G021082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G021082P02AtanArgument = q11EdgeS001G021082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G021082P02AtanArgument = N3.frac (15239609249001959941) (864794226000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (864794226000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864794225999999999 rfl
  have hInt5 : (0 : Int) * 864794226000000000 ≤ (15239609249001959941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15239609249001959941 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G021082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G021082P02AtanMagnitude = N3.frac (15239609249001959941) (864794226000000000) := rfl
  have hInt8 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15239609249001959941 : Int) * 864794226000000000 = (15239609249001959941 : Int) * 864794226000000000 := rfl
  have hBridge11 : q11EdgeS001G021082P02AtanArgument = q11EdgeS001G021082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G021082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G021082P02AtanMagnitude = q11EdgeS001G021082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G021082P02AtanMagnitude = N3.frac (15239609249001959941) (864794226000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (864794226000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864794225999999999 rfl
  have hInt5 : (1 : Int) * 864794226000000000 < (15239609249001959941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14374815023001959940 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G021082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15239609249001959941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15239609249001959941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 864794226000000000 * (15239609249001959941 : Int) = (864794226000000000 : Int) * 1 * (15239609249001959941 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G021082P02AtanMagnitude) = N3.frac (864794226000000000) (15239609249001959941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G021082P02AtanReduced = N3.frac (864794226000000000) (15239609249001959941) := rfl
  have hInt14 : (15239609249001959941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (15239609249001959941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (864794226000000000 : Int) * 15239609249001959941 = (864794226000000000 : Int) * 15239609249001959941 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G021082P02AtanMagnitude) = q11EdgeS001G021082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G021082P02AtanIndex_exact : atIdx q11EdgeS001G021082P02AtanReduced = q11EdgeS001G021082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G021082P02AtanReduced = N3.frac (864794226000000000) (15239609249001959941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (15239609249001959941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15239609249001959940 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (864794226000000000 : Int) * 8 < (1 : Int) * 15239609249001959941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8321255441001959940 rfl
  have hBridge13 : q11EdgeS001G021082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G021082P02AtanIndex]
theorem q11EdgeS001G021082P02AtanRatio_exact : (q11EdgeS001G021082P02AtanReduced - (q11EdgeS001G021082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G021082P02AtanReduced * ((q11EdgeS001G021082P02AtanIndex : Rat) / 4)) = q11EdgeS001G021082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G021082P02AtanReduced = N3.frac (864794226000000000) (15239609249001959941) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G021082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G021082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G021082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G021082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (15239609249001959941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15239609249001959941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((864794226000000000 : Int) * 1 - (0 : Int) * 15239609249001959941) * (15239609249001959941 : Int) = (864794226000000000 : Int) * 15239609249001959941 * 1 := rfl
  have hBridge16 : (q11EdgeS001G021082P02AtanReduced - ((q11EdgeS001G021082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (864794226000000000) (15239609249001959941) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (15239609249001959941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (864794226000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 15239609249001959941 * 1 := rfl
  have hBridge22 : (q11EdgeS001G021082P02AtanReduced * ((q11EdgeS001G021082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G021082P02AtanReduced * ((q11EdgeS001G021082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15239609249001959941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15239609249001959941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (864794226000000000 : Int) * 1 * (15239609249001959941 : Int) = (864794226000000000 : Int) * 15239609249001959941 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G021082P02AtanReduced - ((q11EdgeS001G021082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G021082P02AtanReduced * ((q11EdgeS001G021082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (864794226000000000) (15239609249001959941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G021082P02AtanRatio = N3.frac (864794226000000000) (15239609249001959941) := rfl
  have hInt35 : (15239609249001959941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (15239609249001959941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (864794226000000000 : Int) * 15239609249001959941 = (864794226000000000 : Int) * 15239609249001959941 := rfl
  have hBridge38 : ((q11EdgeS001G021082P02AtanReduced - ((q11EdgeS001G021082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G021082P02AtanReduced * ((q11EdgeS001G021082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G021082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G021082P02AtanDown_exact : rdn q11EdgeS001G021082P02AtanRatio = q11EdgeS001G021082P02AtanDown := by
  have hBridge1 : q11EdgeS001G021082P02AtanRatio = N3.frac (864794226000000000) (15239609249001959941) := rfl
  have hInt2 : 0 < (15239609249001959941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (62393417809 : Int) * 15239609249001959941 ≤ (864794226000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1666018517306010731 rfl
  have hInt4 : (864794226000000000 : Int) * 1099511627776 < ((62393417809 : Int)+1) * 15239609249001959941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13573590731695949209 rfl
  have hBridge5 : (rdn q11EdgeS001G021082P02AtanRatio) = N3.frac (62393417809) 1099511627776 := root129_rdn_cert (62393417809 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G021082P02AtanDown = N3.frac (62393417809) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62393417809 : Int) * 1099511627776 = (62393417809 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G021082P02AtanRatio) = q11EdgeS001G021082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G021082P02AtanUp_exact : rup q11EdgeS001G021082P02AtanRatio = q11EdgeS001G021082P02AtanUp := by
  have hBridge1 : q11EdgeS001G021082P02AtanRatio = N3.frac (864794226000000000) (15239609249001959941) := rfl
  have hInt2 : 0 < (15239609249001959941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((62393417810 : Int)-1) * 15239609249001959941 < (864794226000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1666018517306010730 rfl
  have hInt4 : (864794226000000000 : Int) * 1099511627776 ≤ (62393417810 : Int) * 15239609249001959941 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13573590731695949210 rfl
  have hBridge5 : (rup q11EdgeS001G021082P02AtanRatio) = N3.frac (62393417810) 1099511627776 := root129_rup_cert (62393417810 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G021082P02AtanUp = N3.frac (31196708905) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62393417810 : Int) * 549755813888 = (31196708905 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G021082P02AtanRatio) = q11EdgeS001G021082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G021082P02AtanH0 : Rat := ((8937910208486391771221930479790684709603004471740842305085773169889900030805691236142665991397636865573769462219702607372133 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G021082P02AtanH1 : Rat := ((2462309351473851173690937762907056146620804076498721890402248599625164846317950223158499093593385147 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G021082P02AtanH2 : Rat := ((1221615730604864191166253192338284369781006731960934062520655287669209203493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G021082P02AtanH3 : Rat := ((144327233763181495465866985840851567734210815129855 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G021082P02AtanH4 : Rat := ((13263147568487924976523607 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G021082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G021082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G021082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G021082P02AtanP1 : Rat := ((3892938585888438360481 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G021082P02AtanP2 : Rat := ((15154970833499074173610570839144167302551361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G021082P02AtanP3 : Rat := ((58997370725742413852676871474814142782297314556636884455135164641 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G021082P02AtanP4 : Rat := ((229673140964207622978392633766185454507056704277109561184969992863848693659900042952321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G021082P02AtanP5 : Rat := ((894103432601758388248479525330362557748200484362933613402242486123635327189609747703102949780686548093626401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G021082P02AtanP6 : Rat := ((3480689752550687956221057018394221479822864800587274328962557717015560448426015361077393483096112791123644444334455380790176658881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G021082P02AtanH6_exact : hsum (-q11EdgeS001G021082P02AtanDown ^ 2) 6 0 = q11EdgeS001G021082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G021082P02AtanDown = N3.frac (62393417809) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62393417809 : Int) * (62393417809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3892938585888438360481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanDown) = N3.frac (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P02AtanDown ^ 2) = (q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanDown) := pow_two q11EdgeS001G021082P02AtanDown
  have hBridge8 : (q11EdgeS001G021082P02AtanDown ^ 2) = N3.frac (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P02AtanDown ^ 2)) = N3.frac (-3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G021082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G021082P02AtanH5_exact : hsum (-q11EdgeS001G021082P02AtanDown ^ 2) 5 1 = q11EdgeS001G021082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G021082P02AtanDown = N3.frac (62393417809) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62393417809 : Int) * (62393417809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3892938585888438360481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanDown) = N3.frac (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P02AtanDown ^ 2) = (q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanDown) := pow_two q11EdgeS001G021082P02AtanDown
  have hBridge8 : (q11EdgeS001G021082P02AtanDown ^ 2) = N3.frac (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P02AtanDown ^ 2)) = N3.frac (-3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3892938585888438360481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P02AtanDown ^ 2)) * q11EdgeS001G021082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G021082P02AtanDown ^ 2)) * q11EdgeS001G021082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G021082P02AtanDown ^ 2)) * q11EdgeS001G021082P02AtanH6)) = q11EdgeS001G021082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P02AtanDown ^ 2) 5 0 q11EdgeS001G021082P02AtanH6 q11EdgeS001G021082P02AtanH5 q11EdgeS001G021082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9027434de8442c56 : q11EdgeS001G021082P02AtanH4 = N3.frac (13263147568487924976523607) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G021082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P02AtanH4_exact : hsum (-q11EdgeS001G021082P02AtanDown ^ 2) 4 2 = q11EdgeS001G021082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G021082P02AtanDown = N3.frac (62393417809) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62393417809 : Int) * (62393417809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3892938585888438360481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanDown) = N3.frac (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P02AtanDown ^ 2) = (q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanDown) := pow_two q11EdgeS001G021082P02AtanDown
  have hBridge8 : (q11EdgeS001G021082P02AtanDown ^ 2) = N3.frac (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P02AtanDown ^ 2)) = N3.frac (-3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P02AtanH4 = N3.frac (13263147568487924976523607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9027434de8442c56
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3892938585888438360481 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3892938585888438360481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P02AtanDown ^ 2)) * q11EdgeS001G021082P02AtanH5) = N3.frac (-3892938585888438360481) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3892938585888438360481 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13263147568487924976523607 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G021082P02AtanDown ^ 2)) * q11EdgeS001G021082P02AtanH5)) = N3.frac (13263147568487924976523607) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13263147568487924976523607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13263147568487924976523607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G021082P02AtanDown ^ 2)) * q11EdgeS001G021082P02AtanH5)) = q11EdgeS001G021082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P02AtanDown ^ 2) 4 1 q11EdgeS001G021082P02AtanH5 q11EdgeS001G021082P02AtanH4 q11EdgeS001G021082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5a42e3b24c415987 : q11EdgeS001G021082P02AtanH3 = N3.frac (144327233763181495465866985840851567734210815129855) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G021082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P02AtanH3_exact : hsum (-q11EdgeS001G021082P02AtanDown ^ 2) 3 3 = q11EdgeS001G021082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G021082P02AtanDown = N3.frac (62393417809) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62393417809 : Int) * (62393417809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3892938585888438360481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanDown) = N3.frac (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P02AtanDown ^ 2) = (q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanDown) := pow_two q11EdgeS001G021082P02AtanDown
  have hBridge8 : (q11EdgeS001G021082P02AtanDown ^ 2) = N3.frac (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P02AtanDown ^ 2)) = N3.frac (-3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P02AtanH3 = N3.frac (144327233763181495465866985840851567734210815129855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5a42e3b24c415987
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P02AtanH4 = N3.frac (13263147568487924976523607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9027434de8442c56
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3892938585888438360481 : Int) * (13263147568487924976523607 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-51632618939699062328258942580064458818072374967 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P02AtanDown ^ 2)) * q11EdgeS001G021082P02AtanH4) = N3.frac (-51632618939699062328258942580064458818072374967) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-51632618939699062328258942580064458818072374967 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144327233763181495465866985840851567734210815129855 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G021082P02AtanDown ^ 2)) * q11EdgeS001G021082P02AtanH4)) = N3.frac (144327233763181495465866985840851567734210815129855) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144327233763181495465866985840851567734210815129855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144327233763181495465866985840851567734210815129855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G021082P02AtanDown ^ 2)) * q11EdgeS001G021082P02AtanH4)) = q11EdgeS001G021082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P02AtanDown ^ 2) 3 2 q11EdgeS001G021082P02AtanH4 q11EdgeS001G021082P02AtanH3 q11EdgeS001G021082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5b10b504867c9b4d : q11EdgeS001G021082P02AtanH2 = N3.frac (1221615730604864191166253192338284369781006731960934062520655287669209203493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G021082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P02AtanH2_exact : hsum (-q11EdgeS001G021082P02AtanDown ^ 2) 2 4 = q11EdgeS001G021082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G021082P02AtanDown = N3.frac (62393417809) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62393417809 : Int) * (62393417809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3892938585888438360481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanDown) = N3.frac (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P02AtanDown ^ 2) = (q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanDown) := pow_two q11EdgeS001G021082P02AtanDown
  have hBridge8 : (q11EdgeS001G021082P02AtanDown ^ 2) = N3.frac (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P02AtanDown ^ 2)) = N3.frac (-3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P02AtanH2 = N3.frac (1221615730604864191166253192338284369781006731960934062520655287669209203493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5b10b504867c9b4d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P02AtanH3 = N3.frac (144327233763181495465866985840851567734210815129855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5a42e3b24c415987
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3892938585888438360481 : Int) * (144327233763181495465866985840851567734210815129855 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-561857057311229846994395135311632337487921714773975091523561965315260255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P02AtanDown ^ 2)) * q11EdgeS001G021082P02AtanH3) = N3.frac (-561857057311229846994395135311632337487921714773975091523561965315260255) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-561857057311229846994395135311632337487921714773975091523561965315260255 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221615730604864191166253192338284369781006731960934062520655287669209203493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G021082P02AtanDown ^ 2)) * q11EdgeS001G021082P02AtanH3)) = N3.frac (1221615730604864191166253192338284369781006731960934062520655287669209203493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221615730604864191166253192338284369781006731960934062520655287669209203493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221615730604864191166253192338284369781006731960934062520655287669209203493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G021082P02AtanDown ^ 2)) * q11EdgeS001G021082P02AtanH3)) = q11EdgeS001G021082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P02AtanDown ^ 2) 2 3 q11EdgeS001G021082P02AtanH3 q11EdgeS001G021082P02AtanH2 q11EdgeS001G021082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7886daccff582f24 : q11EdgeS001G021082P02AtanH1 = N3.frac (2462309351473851173690937762907056146620804076498721890402248599625164846317950223158499093593385147) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G021082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P02AtanH1_exact : hsum (-q11EdgeS001G021082P02AtanDown ^ 2) 1 5 = q11EdgeS001G021082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G021082P02AtanDown = N3.frac (62393417809) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62393417809 : Int) * (62393417809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3892938585888438360481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanDown) = N3.frac (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P02AtanDown ^ 2) = (q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanDown) := pow_two q11EdgeS001G021082P02AtanDown
  have hBridge8 : (q11EdgeS001G021082P02AtanDown ^ 2) = N3.frac (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P02AtanDown ^ 2)) = N3.frac (-3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P02AtanH1 = N3.frac (2462309351473851173690937762907056146620804076498721890402248599625164846317950223158499093593385147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7886daccff582f24
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P02AtanH2 = N3.frac (1221615730604864191166253192338284369781006731960934062520655287669209203493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5b10b504867c9b4d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3892938585888438360481 : Int) * (1221615730604864191166253192338284369781006731960934062520655287669209203493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4755675014799971475312307718776545745319646823212058886584457409498936958689612118022116818360133 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P02AtanDown ^ 2)) * q11EdgeS001G021082P02AtanH2) = N3.frac (-4755675014799971475312307718776545745319646823212058886584457409498936958689612118022116818360133) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4755675014799971475312307718776545745319646823212058886584457409498936958689612118022116818360133 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2462309351473851173690937762907056146620804076498721890402248599625164846317950223158499093593385147 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G021082P02AtanDown ^ 2)) * q11EdgeS001G021082P02AtanH2)) = N3.frac (2462309351473851173690937762907056146620804076498721890402248599625164846317950223158499093593385147) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2462309351473851173690937762907056146620804076498721890402248599625164846317950223158499093593385147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2462309351473851173690937762907056146620804076498721890402248599625164846317950223158499093593385147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G021082P02AtanDown ^ 2)) * q11EdgeS001G021082P02AtanH2)) = q11EdgeS001G021082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P02AtanDown ^ 2) 1 4 q11EdgeS001G021082P02AtanH2 q11EdgeS001G021082P02AtanH1 q11EdgeS001G021082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_73a7631907efe5ae : q11EdgeS001G021082P02AtanH0 = N3.frac (8937910208486391771221930479790684709603004471740842305085773169889900030805691236142665991397636865573769462219702607372133) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G021082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P02AtanH0_exact : hsum (-q11EdgeS001G021082P02AtanDown ^ 2) 0 6 = q11EdgeS001G021082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G021082P02AtanDown = N3.frac (62393417809) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62393417809 : Int) * (62393417809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3892938585888438360481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanDown) = N3.frac (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P02AtanDown ^ 2) = (q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanDown) := pow_two q11EdgeS001G021082P02AtanDown
  have hBridge8 : (q11EdgeS001G021082P02AtanDown ^ 2) = N3.frac (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P02AtanDown ^ 2)) = N3.frac (-3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P02AtanH0 = N3.frac (8937910208486391771221930479790684709603004471740842305085773169889900030805691236142665991397636865573769462219702607372133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_73a7631907efe5ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P02AtanH1 = N3.frac (2462309351473851173690937762907056146620804076498721890402248599625164846317950223158499093593385147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7886daccff582f24
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3892938585888438360481 : Int) * (2462309351473851173690937762907056146620804076498721890402248599625164846317950223158499093593385147 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-9585619084746491935829451199751434949426100412417166872461500523443979482663503249055157718040720351635028665867457175707 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P02AtanDown ^ 2)) * q11EdgeS001G021082P02AtanH1) = N3.frac (-9585619084746491935829451199751434949426100412417166872461500523443979482663503249055157718040720351635028665867457175707) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-9585619084746491935829451199751434949426100412417166872461500523443979482663503249055157718040720351635028665867457175707 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8937910208486391771221930479790684709603004471740842305085773169889900030805691236142665991397636865573769462219702607372133 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G021082P02AtanDown ^ 2)) * q11EdgeS001G021082P02AtanH1)) = N3.frac (8937910208486391771221930479790684709603004471740842305085773169889900030805691236142665991397636865573769462219702607372133) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8937910208486391771221930479790684709603004471740842305085773169889900030805691236142665991397636865573769462219702607372133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8937910208486391771221930479790684709603004471740842305085773169889900030805691236142665991397636865573769462219702607372133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G021082P02AtanDown ^ 2)) * q11EdgeS001G021082P02AtanH1)) = q11EdgeS001G021082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P02AtanDown ^ 2) 0 5 q11EdgeS001G021082P02AtanH1 q11EdgeS001G021082P02AtanH0 q11EdgeS001G021082P02AtanH1_exact hBridge33
theorem q11EdgeS001G021082P02AtanP0_exact : (q11EdgeS001G021082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G021082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G021082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G021082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_40d488056e10942d : q11EdgeS001G021082P02AtanP1 = N3.frac (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G021082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P02AtanP1_exact : (q11EdgeS001G021082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G021082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G021082P02AtanP1 = N3.frac (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_40d488056e10942d
  have hBridge2 : q11EdgeS001G021082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G021082P02AtanDown = N3.frac (62393417809) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62393417809 : Int) * (62393417809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3892938585888438360481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanDown) = N3.frac (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P02AtanDown ^ 2) = (q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanDown) := pow_two q11EdgeS001G021082P02AtanDown
  have hBridge10 : (q11EdgeS001G021082P02AtanDown ^ 2) = N3.frac (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3892938585888438360481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3892938585888438360481 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P02AtanP0 * (q11EdgeS001G021082P02AtanDown ^ 2)) = N3.frac (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3892938585888438360481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3892938585888438360481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P02AtanP0 * (q11EdgeS001G021082P02AtanDown ^ 2)) = q11EdgeS001G021082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P02AtanDown ^ 2) 0 q11EdgeS001G021082P02AtanP0 q11EdgeS001G021082P02AtanP1 q11EdgeS001G021082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_87ca1a05ad6a8017 : q11EdgeS001G021082P02AtanP2 = N3.frac (15154970833499074173610570839144167302551361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G021082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P02AtanP2_exact : (q11EdgeS001G021082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G021082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G021082P02AtanP2 = N3.frac (15154970833499074173610570839144167302551361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_87ca1a05ad6a8017
  have hBridge2 : q11EdgeS001G021082P02AtanP1 = N3.frac (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_40d488056e10942d
  have hBridge3 : q11EdgeS001G021082P02AtanDown = N3.frac (62393417809) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62393417809 : Int) * (62393417809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3892938585888438360481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanDown) = N3.frac (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P02AtanDown ^ 2) = (q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanDown) := pow_two q11EdgeS001G021082P02AtanDown
  have hBridge10 : (q11EdgeS001G021082P02AtanDown ^ 2) = N3.frac (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3892938585888438360481 : Int) * (3892938585888438360481 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (15154970833499074173610570839144167302551361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P02AtanP1 * (q11EdgeS001G021082P02AtanDown ^ 2)) = N3.frac (15154970833499074173610570839144167302551361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15154970833499074173610570839144167302551361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (15154970833499074173610570839144167302551361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P02AtanP1 * (q11EdgeS001G021082P02AtanDown ^ 2)) = q11EdgeS001G021082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P02AtanDown ^ 2) 1 q11EdgeS001G021082P02AtanP1 q11EdgeS001G021082P02AtanP2 q11EdgeS001G021082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_04489e394c72b9b8 : q11EdgeS001G021082P02AtanP3 = N3.frac (58997370725742413852676871474814142782297314556636884455135164641) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G021082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P02AtanP3_exact : (q11EdgeS001G021082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G021082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G021082P02AtanP3 = N3.frac (58997370725742413852676871474814142782297314556636884455135164641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_04489e394c72b9b8
  have hBridge2 : q11EdgeS001G021082P02AtanP2 = N3.frac (15154970833499074173610570839144167302551361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_87ca1a05ad6a8017
  have hBridge3 : q11EdgeS001G021082P02AtanDown = N3.frac (62393417809) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62393417809 : Int) * (62393417809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3892938585888438360481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanDown) = N3.frac (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P02AtanDown ^ 2) = (q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanDown) := pow_two q11EdgeS001G021082P02AtanDown
  have hBridge10 : (q11EdgeS001G021082P02AtanDown ^ 2) = N3.frac (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15154970833499074173610570839144167302551361 : Int) * (3892938585888438360481 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (58997370725742413852676871474814142782297314556636884455135164641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P02AtanP2 * (q11EdgeS001G021082P02AtanDown ^ 2)) = N3.frac (58997370725742413852676871474814142782297314556636884455135164641) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58997370725742413852676871474814142782297314556636884455135164641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (58997370725742413852676871474814142782297314556636884455135164641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P02AtanP2 * (q11EdgeS001G021082P02AtanDown ^ 2)) = q11EdgeS001G021082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P02AtanDown ^ 2) 2 q11EdgeS001G021082P02AtanP2 q11EdgeS001G021082P02AtanP3 q11EdgeS001G021082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_32a3a60419e98919 : q11EdgeS001G021082P02AtanP4 = N3.frac (229673140964207622978392633766185454507056704277109561184969992863848693659900042952321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G021082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P02AtanP4_exact : (q11EdgeS001G021082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G021082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G021082P02AtanP4 = N3.frac (229673140964207622978392633766185454507056704277109561184969992863848693659900042952321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_32a3a60419e98919
  have hBridge2 : q11EdgeS001G021082P02AtanP3 = N3.frac (58997370725742413852676871474814142782297314556636884455135164641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_04489e394c72b9b8
  have hBridge3 : q11EdgeS001G021082P02AtanDown = N3.frac (62393417809) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62393417809 : Int) * (62393417809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3892938585888438360481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanDown) = N3.frac (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P02AtanDown ^ 2) = (q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanDown) := pow_two q11EdgeS001G021082P02AtanDown
  have hBridge10 : (q11EdgeS001G021082P02AtanDown ^ 2) = N3.frac (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58997370725742413852676871474814142782297314556636884455135164641 : Int) * (3892938585888438360481 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (229673140964207622978392633766185454507056704277109561184969992863848693659900042952321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P02AtanP3 * (q11EdgeS001G021082P02AtanDown ^ 2)) = N3.frac (229673140964207622978392633766185454507056704277109561184969992863848693659900042952321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (229673140964207622978392633766185454507056704277109561184969992863848693659900042952321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (229673140964207622978392633766185454507056704277109561184969992863848693659900042952321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P02AtanP3 * (q11EdgeS001G021082P02AtanDown ^ 2)) = q11EdgeS001G021082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P02AtanDown ^ 2) 3 q11EdgeS001G021082P02AtanP3 q11EdgeS001G021082P02AtanP4 q11EdgeS001G021082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5d2d002d957021d5 : q11EdgeS001G021082P02AtanP5 = N3.frac (894103432601758388248479525330362557748200484362933613402242486123635327189609747703102949780686548093626401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G021082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P02AtanP5_exact : (q11EdgeS001G021082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G021082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G021082P02AtanP5 = N3.frac (894103432601758388248479525330362557748200484362933613402242486123635327189609747703102949780686548093626401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5d2d002d957021d5
  have hBridge2 : q11EdgeS001G021082P02AtanP4 = N3.frac (229673140964207622978392633766185454507056704277109561184969992863848693659900042952321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_32a3a60419e98919
  have hBridge3 : q11EdgeS001G021082P02AtanDown = N3.frac (62393417809) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62393417809 : Int) * (62393417809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3892938585888438360481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanDown) = N3.frac (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P02AtanDown ^ 2) = (q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanDown) := pow_two q11EdgeS001G021082P02AtanDown
  have hBridge10 : (q11EdgeS001G021082P02AtanDown ^ 2) = N3.frac (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (229673140964207622978392633766185454507056704277109561184969992863848693659900042952321 : Int) * (3892938585888438360481 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (894103432601758388248479525330362557748200484362933613402242486123635327189609747703102949780686548093626401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P02AtanP4 * (q11EdgeS001G021082P02AtanDown ^ 2)) = N3.frac (894103432601758388248479525330362557748200484362933613402242486123635327189609747703102949780686548093626401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (894103432601758388248479525330362557748200484362933613402242486123635327189609747703102949780686548093626401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (894103432601758388248479525330362557748200484362933613402242486123635327189609747703102949780686548093626401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P02AtanP4 * (q11EdgeS001G021082P02AtanDown ^ 2)) = q11EdgeS001G021082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P02AtanDown ^ 2) 4 q11EdgeS001G021082P02AtanP4 q11EdgeS001G021082P02AtanP5 q11EdgeS001G021082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_67fba3fb19b7142e : q11EdgeS001G021082P02AtanP6 = N3.frac (3480689752550687956221057018394221479822864800587274328962557717015560448426015361077393483096112791123644444334455380790176658881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G021082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P02AtanP6_exact : (q11EdgeS001G021082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G021082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G021082P02AtanP6 = N3.frac (3480689752550687956221057018394221479822864800587274328962557717015560448426015361077393483096112791123644444334455380790176658881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_67fba3fb19b7142e
  have hBridge2 : q11EdgeS001G021082P02AtanP5 = N3.frac (894103432601758388248479525330362557748200484362933613402242486123635327189609747703102949780686548093626401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5d2d002d957021d5
  have hBridge3 : q11EdgeS001G021082P02AtanDown = N3.frac (62393417809) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62393417809 : Int) * (62393417809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3892938585888438360481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanDown) = N3.frac (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P02AtanDown ^ 2) = (q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanDown) := pow_two q11EdgeS001G021082P02AtanDown
  have hBridge10 : (q11EdgeS001G021082P02AtanDown ^ 2) = N3.frac (3892938585888438360481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (894103432601758388248479525330362557748200484362933613402242486123635327189609747703102949780686548093626401 : Int) * (3892938585888438360481 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3480689752550687956221057018394221479822864800587274328962557717015560448426015361077393483096112791123644444334455380790176658881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P02AtanP5 * (q11EdgeS001G021082P02AtanDown ^ 2)) = N3.frac (3480689752550687956221057018394221479822864800587274328962557717015560448426015361077393483096112791123644444334455380790176658881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3480689752550687956221057018394221479822864800587274328962557717015560448426015361077393483096112791123644444334455380790176658881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3480689752550687956221057018394221479822864800587274328962557717015560448426015361077393483096112791123644444334455380790176658881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P02AtanP5 * (q11EdgeS001G021082P02AtanDown ^ 2)) = q11EdgeS001G021082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P02AtanDown ^ 2) 5 q11EdgeS001G021082P02AtanP5 q11EdgeS001G021082P02AtanP6 q11EdgeS001G021082P02AtanP5_exact hBridge19
def q11EdgeS001G021082P02AtanSeries : QI := ⟨((8764310777704160668657535054200773600276469506481774347188716599022024828072343898619058481420503800331683827512061133607335378622222531620260883328528457598951 : Rat) / (45045 * 2 ^ 520)), ((8764310777844781337109379785454644570483552076841661249286009248036116677263212732945522501451448830608068093634097400660891291211278316884850368679740941858841 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G021082P02AtanShifted : QI := ⟨((8764310777704160668657535054200773600276469506481774347188716599022024828072343898619058481420503800331683827512061133607335378622222531620260883328528457598951 : Rat) / (45045 * 2 ^ 520)), ((8764310777844781337109379785454644570483552076841661249286009248036116677263212732945522501451448830608068093634097400660891291211278316884850368679740941858841 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G021082P02AtanPositive : QI := ⟨((4465108633895438365007857813527512282433487269328559436308887160524264247386943139417871349348108710558259359385321629764215732709651224133513299548773584267485569609270999307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4465108633898120491419770860512286476325689300923721642878120996350212577877175661440576351212948523265131079006141185392533311854236431565121402065421506302917116636113749749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G021082P02AtanValue : QI := ⟨((104048890725 : Rat) / 68719476736), ((832391125801 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_49a5f35bb14acfdd : q11EdgeS001G021082P02AtanSeries.lo = N3.frac (8764310777704160668657535054200773600276469506481774347188716599022024828072343898619058481420503800331683827512061133607335378622222531620260883328528457598951) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_09de2080deba7610 : q11EdgeS001G021082P02AtanSeries.hi = N3.frac (8764310777844781337109379785454644570483552076841661249286009248036116677263212732945522501451448830608068093634097400660891291211278316884850368679740941858841) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P02AtanSeries_exact : atser q11EdgeS001G021082P02AtanRatio = q11EdgeS001G021082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G021082P02AtanRatio q11EdgeS001G021082P02AtanDown q11EdgeS001G021082P02AtanUp q11EdgeS001G021082P02AtanH0 q11EdgeS001G021082P02AtanP6 q11EdgeS001G021082P02AtanSeries
    q11EdgeS001G021082P02AtanDown_exact q11EdgeS001G021082P02AtanUp_exact q11EdgeS001G021082P02AtanH0_exact q11EdgeS001G021082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P02AtanDown = N3.frac (62393417809) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G021082P02AtanUp = N3.frac (31196708905) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G021082P02AtanH0 = N3.frac (8937910208486391771221930479790684709603004471740842305085773169889900030805691236142665991397636865573769462219702607372133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_73a7631907efe5ae
  have hBridge7 : q11EdgeS001G021082P02AtanP6 = N3.frac (3480689752550687956221057018394221479822864800587274328962557717015560448426015361077393483096112791123644444334455380790176658881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_67fba3fb19b7142e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (62393417809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62393417809 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G021082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (62393417809 : Int) * (8937910208486391771221930479790684709603004471740842305085773169889900030805691236142665991397636865573769462219702607372133 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (557666765977417739272709450889132021952448092527021707510799290970742871151301464191699040732407956809005366567319145333496177812516597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanH0) = N3.frac (557666765977417739272709450889132021952448092527021707510799290970742871151301464191699040732407956809005366567319145333496177812516597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (62393417809 : Int) * (3480689752550687956221057018394221479822864800587274328962557717015560448426015361077393483096112791123644444334455380790176658881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (217172129994399897102884711312282459061870266814361275775460973155029051612939772848753807975509544280366694394121317508109684840481903411729 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanP6) = N3.frac (217172129994399897102884711312282459061870266814361275775460973155029051612939772848753807975509544280366694394121317508109684840481903411729) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (217172129994399897102884711312282459061870266814361275775460973155029051612939772848753807975509544280366694394121317508109684840481903411729 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (217172129994399897102884711312282459061870266814361275775460973155029051612939772848753807975509544280366694394121317508109684840481903411729 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanP6) / (13 : Rat)) = N3.frac (217172129994399897102884711312282459061870266814361275775460973155029051612939772848753807975509544280366694394121317508109684840481903411729) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((557666765977417739272709450889132021952448092527021707510799290970742871151301464191699040732407956809005366567319145333496177812516597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (217172129994399897102884711312282459061870266814361275775460973155029051612939772848753807975509544280366694394121317508109684840481903411729 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8764310777704160668657535054200773600276469506481774347188716599022024828072343898619058481420503800331683827512061133607335378622222531620260883328528457598951 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanH0) - ((q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanP6) / (13 : Rat))) = N3.frac (8764310777704160668657535054200773600276469506481774347188716599022024828072343898619058481420503800331683827512061133607335378622222531620260883328528457598951) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((557666765977417739272709450889132021952448092527021707510799290970742871151301464191699040732407956809005366567319145333496177812516597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (217172129994399897102884711312282459061870266814361275775460973155029051612939772848753807975509544280366694394121317508109684840481903411729 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8764310777704162173660395915392060523267518900599215645949665622545665952016887862970386159093129642195573097793202996548527529882952862820376827868119100880921 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanH0) + ((q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanP6) / (13 : Rat))) = N3.frac (8764310777704162173660395915392060523267518900599215645949665622545665952016887862970386159093129642195573097793202996548527529882952862820376827868119100880921) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((31196708905 : Int) * 1099511627776 - (62393417809 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G021082P02AtanUp - q11EdgeS001G021082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((8764310777704162173660395915392060523267518900599215645949665622545665952016887862970386159093129642195573097793202996548527529882952862820376827868119100880921 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8764310777844781337109379785454644570483552076841661249286009248036116677263212732945522501451448830608068093634097400660891291211278316884850368679740941858841 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanH0) + ((q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G021082P02AtanUp - q11EdgeS001G021082P02AtanDown)) = N3.frac (8764310777844781337109379785454644570483552076841661249286009248036116677263212732945522501451448830608068093634097400660891291211278316884850368679740941858841) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G021082P02AtanSeries.lo = N3.frac (8764310777704160668657535054200773600276469506481774347188716599022024828072343898619058481420503800331683827512061133607335378622222531620260883328528457598951) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49a5f35bb14acfdd
  have hBridge52 : q11EdgeS001G021082P02AtanSeries.hi = N3.frac (8764310777844781337109379785454644570483552076841661249286009248036116677263212732945522501451448830608068093634097400660891291211278316884850368679740941858841) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09de2080deba7610
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (8764310777704160668657535054200773600276469506481774347188716599022024828072343898619058481420503800331683827512061133607335378622222531620260883328528457598951 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8764310777704160668657535054200773600276469506481774347188716599022024828072343898619058481420503800331683827512061133607335378622222531620260883328528457598951 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanH0) - ((q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanP6) / (13 : Rat))) = q11EdgeS001G021082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (8764310777844781337109379785454644570483552076841661249286009248036116677263212732945522501451448830608068093634097400660891291211278316884850368679740941858841 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8764310777844781337109379785454644570483552076841661249286009248036116677263212732945522501451448830608068093634097400660891291211278316884850368679740941858841 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanH0) + ((q11EdgeS001G021082P02AtanDown * q11EdgeS001G021082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G021082P02AtanUp - q11EdgeS001G021082P02AtanDown)) = q11EdgeS001G021082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d236abb3fdf03167 : q11EdgeS001G021082P02AtanShifted.lo = N3.frac (8764310777704160668657535054200773600276469506481774347188716599022024828072343898619058481420503800331683827512061133607335378622222531620260883328528457598951) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e730c922eec9639 : q11EdgeS001G021082P02AtanShifted.hi = N3.frac (8764310777844781337109379785454644570483552076841661249286009248036116677263212732945522501451448830608068093634097400660891291211278316884850368679740941858841) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P02AtanShifted_exact : atanS q11EdgeS001G021082P02AtanReduced = q11EdgeS001G021082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G021082P02AtanReduced q11EdgeS001G021082P02AtanRatio q11EdgeS001G021082P02AtanIndex q11EdgeS001G021082P02AtanSeries q11EdgeS001G021082P02AtanShifted
    q11EdgeS001G021082P02AtanIndex_exact q11EdgeS001G021082P02AtanRatio_exact q11EdgeS001G021082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P02AtanSeries.lo = N3.frac (8764310777704160668657535054200773600276469506481774347188716599022024828072343898619058481420503800331683827512061133607335378622222531620260883328528457598951) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49a5f35bb14acfdd
  have hBridge5 : q11EdgeS001G021082P02AtanSeries.hi = N3.frac (8764310777844781337109379785454644570483552076841661249286009248036116677263212732945522501451448830608068093634097400660891291211278316884850368679740941858841) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09de2080deba7610
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8764310777704160668657535054200773600276469506481774347188716599022024828072343898619058481420503800331683827512061133607335378622222531620260883328528457598951 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8764310777704160668657535054200773600276469506481774347188716599022024828072343898619058481420503800331683827512061133607335378622222531620260883328528457598951 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G021082P02AtanSeries.lo) = N3.frac (8764310777704160668657535054200773600276469506481774347188716599022024828072343898619058481420503800331683827512061133607335378622222531620260883328528457598951) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8764310777844781337109379785454644570483552076841661249286009248036116677263212732945522501451448830608068093634097400660891291211278316884850368679740941858841 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8764310777844781337109379785454644570483552076841661249286009248036116677263212732945522501451448830608068093634097400660891291211278316884850368679740941858841 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G021082P02AtanSeries.hi) = N3.frac (8764310777844781337109379785454644570483552076841661249286009248036116677263212732945522501451448830608068093634097400660891291211278316884850368679740941858841) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G021082P02AtanShifted.lo = N3.frac (8764310777704160668657535054200773600276469506481774347188716599022024828072343898619058481420503800331683827512061133607335378622222531620260883328528457598951) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d236abb3fdf03167
  have hBridge17 : q11EdgeS001G021082P02AtanShifted.hi = N3.frac (8764310777844781337109379785454644570483552076841661249286009248036116677263212732945522501451448830608068093634097400660891291211278316884850368679740941858841) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e730c922eec9639
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (8764310777704160668657535054200773600276469506481774347188716599022024828072343898619058481420503800331683827512061133607335378622222531620260883328528457598951 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8764310777704160668657535054200773600276469506481774347188716599022024828072343898619058481420503800331683827512061133607335378622222531620260883328528457598951 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G021082P02AtanSeries.lo) = q11EdgeS001G021082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (8764310777844781337109379785454644570483552076841661249286009248036116677263212732945522501451448830608068093634097400660891291211278316884850368679740941858841 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8764310777844781337109379785454644570483552076841661249286009248036116677263212732945522501451448830608068093634097400660891291211278316884850368679740941858841 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G021082P02AtanSeries.hi) = q11EdgeS001G021082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G021082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b44588ec8bf8ab54 : q11EdgeS001G021082P02AtanPositive.lo = N3.frac (4465108633895438365007857813527512282433487269328559436308887160524264247386943139417871349348108710558259359385321629764215732709651224133513299548773584267485569609270999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_88135b60592df9fc : q11EdgeS001G021082P02AtanPositive.hi = N3.frac (4465108633898120491419770860512286476325689300923721642878120996350212577877175661440576351212948523265131079006141185392533311854236431565121402065421506302917116636113749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P02AtanPositive_exact : atanP q11EdgeS001G021082P02AtanMagnitude = q11EdgeS001G021082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G021082P02AtanMagnitude q11EdgeS001G021082P02AtanReduced q11EdgeS001G021082P02AtanShifted q11EdgeS001G021082P02AtanPositive
    q11EdgeS001G021082P02AtanReduced_exact q11EdgeS001G021082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P02AtanMagnitude = N3.frac (15239609249001959941) (864794226000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (864794226000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864794225999999999 rfl
  have hInt7 : (1 : Int) * 864794226000000000 < (15239609249001959941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14374815023001959940 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G021082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G021082P02AtanShifted.lo = N3.frac (8764310777704160668657535054200773600276469506481774347188716599022024828072343898619058481420503800331683827512061133607335378622222531620260883328528457598951) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d236abb3fdf03167
  have hBridge24 : q11EdgeS001G021082P02AtanShifted.hi = N3.frac (8764310777844781337109379785454644570483552076841661249286009248036116677263212732945522501451448830608068093634097400660891291211278316884850368679740941858841) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e730c922eec9639
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (8764310777844781337109379785454644570483552076841661249286009248036116677263212732945522501451448830608068093634097400660891291211278316884850368679740941858841 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4465108633895438365007857813527512282433487269328559436308887160524264247386943139417871349348108710558259359385321629764215732709651224133513299548773584267485569609270999307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G021082P02AtanShifted.hi) = N3.frac (4465108633895438365007857813527512282433487269328559436308887160524264247386943139417871349348108710558259359385321629764215732709651224133513299548773584267485569609270999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (8764310777704160668657535054200773600276469506481774347188716599022024828072343898619058481420503800331683827512061133607335378622222531620260883328528457598951 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4465108633898120491419770860512286476325689300923721642878120996350212577877175661440576351212948523265131079006141185392533311854236431565121402065421506302917116636113749749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G021082P02AtanShifted.lo) = N3.frac (4465108633898120491419770860512286476325689300923721642878120996350212577877175661440576351212948523265131079006141185392533311854236431565121402065421506302917116636113749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G021082P02AtanPositive.lo = N3.frac (4465108633895438365007857813527512282433487269328559436308887160524264247386943139417871349348108710558259359385321629764215732709651224133513299548773584267485569609270999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b44588ec8bf8ab54
  have hBridge46 : q11EdgeS001G021082P02AtanPositive.hi = N3.frac (4465108633898120491419770860512286476325689300923721642878120996350212577877175661440576351212948523265131079006141185392533311854236431565121402065421506302917116636113749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88135b60592df9fc
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4465108633895438365007857813527512282433487269328559436308887160524264247386943139417871349348108710558259359385321629764215732709651224133513299548773584267485569609270999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4465108633895438365007857813527512282433487269328559436308887160524264247386943139417871349348108710558259359385321629764215732709651224133513299548773584267485569609270999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G021082P02AtanShifted.hi) = q11EdgeS001G021082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4465108633898120491419770860512286476325689300923721642878120996350212577877175661440576351212948523265131079006141185392533311854236431565121402065421506302917116636113749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4465108633898120491419770860512286476325689300923721642878120996350212577877175661440576351212948523265131079006141185392533311854236431565121402065421506302917116636113749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G021082P02AtanShifted.lo) = q11EdgeS001G021082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G021082P02AtanValue_exact : atanI q11EdgeS001G021082P02AtanArgument = q11EdgeS001G021082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G021082P02AtanArgument q11EdgeS001G021082P02AtanMagnitude q11EdgeS001G021082P02AtanPositive q11EdgeS001G021082P02AtanValue
    q11EdgeS001G021082P02AtanMagnitude_exact q11EdgeS001G021082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P02AtanArgument = N3.frac (15239609249001959941) (864794226000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (864794226000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864794225999999999 rfl
  have hInt7 : (0 : Int) * 864794226000000000 ≤ (15239609249001959941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15239609249001959941 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G021082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G021082P02AtanPositive.lo = N3.frac (4465108633895438365007857813527512282433487269328559436308887160524264247386943139417871349348108710558259359385321629764215732709651224133513299548773584267485569609270999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b44588ec8bf8ab54
  have hBridge10 : q11EdgeS001G021082P02AtanPositive.hi = N3.frac (4465108633898120491419770860512286476325689300923721642878120996350212577877175661440576351212948523265131079006141185392533311854236431565121402065421506302917116636113749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88135b60592df9fc
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1664782251600 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4465108633895438365007857813527512282433487269328559436308887160524264247386943139417871349348108710558259359385321629764215732709651224133513299548773584267485569609270999307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1454794687454331699416283229466883960331336816822488657084834614940237449461674517233888696835440436993771284305438982351183074659500470806763487544421791680112748749737951232 rfl
  have hInt13 : (4465108633895438365007857813527512282433487269328559436308887160524264247386943139417871349348108710558259359385321629764215732709651224133513299548773584267485569609270999307 : Int) * 1099511627776 < ((1664782251600 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1494202911199302511278599368405100115900636002457708411760662578577569487719296789260449329340966618183462529425079885621020751762687679794980182960847046719887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G021082P02AtanPositive.lo) = N3.frac (1664782251600) 1099511627776 := root129_rdn_cert (1664782251600 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1664782251602 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4465108633898120491419770860512286476325689300923721642878120996350212577877175661440576351212948523265131079006141185392533311854236431565121402065421506302917116636113749749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1454826265864214057122443245808192716350343589236546858404131697607602870198847841806688681482526562924124578639363999917570327695349311595258713304432371385878453218101428223 rfl
  have hInt17 : (4465108633898120491419770860512286476325689300923721642878120996350212577877175661440576351212948523265131079006141185392533311854236431565121402065421506302917116636113749749 : Int) * 1099511627776 ≤ (1664782251602 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1494171332789420153572439352063791359881629230043650210441365495910204066982123464687649344693880492253109235091154868054633498726838839006484957200836467014121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G021082P02AtanPositive.hi) = N3.frac (1664782251602) 1099511627776 := root129_rup_cert (1664782251602 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G021082P02AtanValue.lo = N3.frac (104048890725) (68719476736) := rfl
  have hBridge20 : q11EdgeS001G021082P02AtanValue.hi = N3.frac (832391125801) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1664782251600 : Int) * 68719476736 = (104048890725 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G021082P02AtanPositive.lo) = q11EdgeS001G021082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1664782251602 : Int) * 549755813888 = (832391125801 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G021082P02AtanPositive.hi) = q11EdgeS001G021082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G021082P02 : EV := ⟨⟨((-564766678157 : Rat) / 1099511627776), ((-282383339077 : Rat) / 549755813888)⟩, ⟨((353953704217 : Rat) / 549755813888), ((707907408435 : Rat) / 1099511627776)⟩, ⟨((104048890725 : Rat) / 68719476736), ((832391125801 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G021082P02AtU_exact : edge q11EdgeS001G021082P02U q11EdgeS001G021082Y = q11EdgeS001G021082P02 := by
  refine q11Edge082_exact q11EdgeS001G021082P02U q11EdgeS001G021082Y q11EdgeS001G021082P02LogArgument q11EdgeS001G021082P02AtanArgument q11EdgeS001G021082P02LogValue q11EdgeS001G021082P02AtanValue q11EdgeS001G021082P02
    q11EdgeS001G021082P02LogArgument_exact q11EdgeS001G021082P02AtanArgument_exact q11EdgeS001G021082P02LogValue_exact q11EdgeS001G021082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P02U = N3.frac (15239609249001959941) (8017826439554045000) := rfl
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
  have hInt18 : (0 : Int) * 8017826439554045000 ≤ (15239609249001959941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15239609249001959941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G021082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1603565287910809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1603565287910808 rfl
  have hInt22 : (0 : Int) * 1603565287910809 ≤ (172958845200000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172958845200000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G021082P02LogValue.lo = N3.frac (353953704217) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G021082P02LogValue.hi = N3.frac (707907408435) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (353953704217 : Int) * (549755813888 : Int) = (353953704217 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P02LogValue.lo) = N3.frac (353953704217) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (707907408435 : Int) * (1099511627776 : Int) = (707907408435 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P02LogValue.hi) = N3.frac (707907408435) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G021082P02AtanValue.lo = N3.frac (104048890725) (68719476736) := rfl
  have hBridge37 : q11EdgeS001G021082P02AtanValue.hi = N3.frac (832391125801) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((353953704217 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-195802109671 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P02LogValue.lo) - (1 : Rat)) = N3.frac (-195802109671) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4407846699889759244737576960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15239609249001959941 : Int) * (-195802109671 : Int) * (4407846699889759244737576960000 : Int) = (-2983947641516267707661630689411 : Int) * 8017826439554045000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P02LogValue.lo) - (1 : Rat))) = N3.frac (-2983947641516267707661630689411) (4407846699889759244737576960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (860907558572218602487808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (172958845200000 : Int) * (104048890725 : Int) * (860907558572218602487808 : Int) = (140595124876070240390625 : Int) * 1603565287910809 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS001G021082Y * q11EdgeS001G021082P02AtanValue.lo) = N3.frac (140595124876070240390625) (860907558572218602487808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4407846699889759244737576960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (860907558572218602487808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (4407846699889759244737576960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2983947641516267707661630689411 : Int) * 860907558572218602487808 + (140595124876070240390625 : Int) * 4407846699889759244737576960000) * (4407846699889759244737576960000 : Int) = (-2264100602150788076861630689411 : Int) * 4407846699889759244737576960000 * 860907558572218602487808 := rfl
  have hBridge57 : ((q11EdgeS001G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P02AtanValue.lo)) = N3.frac (-2264100602150788076861630689411) (4407846699889759244737576960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((707907408435 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-391604219341 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P02LogValue.hi) - (1 : Rat)) = N3.frac (-391604219341) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8815693399779518489475153920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (15239609249001959941 : Int) * (-391604219341 : Int) * (8815693399779518489475153920000 : Int) = (-5967895283017295806074259418881 : Int) * 8017826439554045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P02LogValue.hi) - (1 : Rat))) = N3.frac (-5967895283017295806074259418881) (8815693399779518489475153920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (6887260468577748819902464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (172958845200000 : Int) * (832391125801 : Int) * (6887260468577748819902464 : Int) = (1124760999009913164103125 : Int) * 1603565287910809 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G021082Y * q11EdgeS001G021082P02AtanValue.hi) = N3.frac (1124760999009913164103125) (6887260468577748819902464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8815693399779518489475153920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (6887260468577748819902464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8815693399779518489475153920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5967895283017295806074259418881 : Int) * 6887260468577748819902464 + (1124760999009913164103125 : Int) * 8815693399779518489475153920000) * (8815693399779518489475153920000 : Int) = (-4528201204284606956022259418881 : Int) * 8815693399779518489475153920000 * 6887260468577748819902464 := rfl
  have hBridge77 : ((q11EdgeS001G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P02AtanValue.hi)) = N3.frac (-4528201204284606956022259418881) (8815693399779518489475153920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4407846699889759244737576960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-564766678157 : Int) * 4407846699889759244737576960000 ≤ (-2264100602150788076861630689411 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2599461761578362060292766040064 rfl
  have hInt80 : (-2264100602150788076861630689411 : Int) * 1099511627776 < ((-564766678157 : Int)+1) * 4407846699889759244737576960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1808384938311397184444810919935 rfl
  have hBridge81 : (rdn ((q11EdgeS001G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P02AtanValue.lo))) = N3.frac (-564766678157) 1099511627776 := root129_rdn_cert (-564766678157 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8815693399779518489475153920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-564766678154 : Int)-1) * 8815693399779518489475153920000 < (-4528201204284606956022259418881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6225366909879109062530479161343 rfl
  have hInt84 : (-4528201204284606956022259418881 : Int) * 1099511627776 ≤ (-564766678154 : Int) * 8815693399779518489475153920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2590326489900409426944674758656 rfl
  have hBridge85 : (rup ((q11EdgeS001G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P02AtanValue.hi))) = N3.frac (-564766678154) 1099511627776 := root129_rup_cert (-564766678154 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G021082P02.g.lo = N3.frac (-564766678157) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-564766678157 : Int) * 1099511627776 = (-564766678157 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P02AtanValue.lo))) = q11EdgeS001G021082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G021082P02.g.hi = N3.frac (-282383339077) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-564766678154 : Int) * 549755813888 = (-282383339077 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P02AtanValue.hi))) = q11EdgeS001G021082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G021082P02.l.lo = N3.frac (353953704217) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (353953704217 : Int) * 549755813888 = (353953704217 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P02LogValue.lo) = q11EdgeS001G021082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G021082P02.l.hi = N3.frac (707907408435) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (707907408435 : Int) * 1099511627776 = (707907408435 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P02LogValue.hi) = q11EdgeS001G021082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G021082P02.a.lo = N3.frac (104048890725) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (104048890725 : Int) * 68719476736 = (104048890725 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS001G021082P02AtanValue.lo = q11EdgeS001G021082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G021082P02.a.hi = N3.frac (832391125801) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (832391125801 : Int) * 549755813888 = (832391125801 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G021082P02AtanValue.hi = q11EdgeS001G021082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G021082P02_exact : edge (q11EdgeS001G021082X - pinnedEdge 2) q11EdgeS001G021082Y = q11EdgeS001G021082P02 := by
  rw [q11EdgeS001G021082P02U_exact]
  exact q11EdgeS001G021082P02AtU_exact

end Li2Lean.P0.Q11Data
end
