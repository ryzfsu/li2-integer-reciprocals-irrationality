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
def q11EdgeS000G015082F00U : Rat := ((14532247214512135595829 : Rat) / 5000706731023829605000)
def q11EdgeS000G015082F00LogArgument : Rat := ((211204739944506048125517213409327124842197241 : Rat) / 25007067809707036093241710360074456025000000)
def q11EdgeS000G015082F00AtanArgument : Rat := ((14532247214512135595829 : Rat) / 136128030950000000000)
theorem q11EdgeS000G015082F00U_exact : q11EdgeS000G015082X + frequencyEdge 0 = q11EdgeS000G015082F00U := by
  have hBridge1 : q11EdgeS000G015082X = N3.frac (12031893849000220793329) (5000706731023829605000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031893849000220793329 : Int) * 2 + (1 : Int) * 5000706731023829605000) * (5000706731023829605000 : Int) = (14532247214512135595829 : Int) * 5000706731023829605000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G015082X + frequencyEdge 0) = N3.frac (14532247214512135595829) (5000706731023829605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G015082F00U = N3.frac (14532247214512135595829) (5000706731023829605000) := rfl
  have hInt9 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14532247214512135595829 : Int) * 5000706731023829605000 = (14532247214512135595829 : Int) * 5000706731023829605000 := rfl
  have hBridge12 : (q11EdgeS000G015082X + frequencyEdge 0) = q11EdgeS000G015082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G015082F00LogArgument_exact : q11EdgeS000G015082F00U ^ 2 + q11EdgeS000G015082Y ^ 2 = q11EdgeS000G015082F00LogArgument := by
  have hBridge1 : q11EdgeS000G015082F00U = N3.frac (14532247214512135595829) (5000706731023829605000) := rfl
  have hInt2 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14532247214512135595829 : Int) * (14532247214512135595829 : Int) * (25007067809707036093241710360074456025000000 : Int) = (211186209103695723967614713409327124842197241 : Int) * 5000706731023829605000 * 5000706731023829605000 := rfl
  have hBridge6 : (q11EdgeS000G015082F00U * q11EdgeS000G015082F00U) = N3.frac (211186209103695723967614713409327124842197241) (25007067809707036093241710360074456025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F00U ^ 2) = (q11EdgeS000G015082F00U * q11EdgeS000G015082F00U) := pow_two q11EdgeS000G015082F00U
  have hBridge8 : (q11EdgeS000G015082F00U ^ 2) = N3.frac (211186209103695723967614713409327124842197241) (25007067809707036093241710360074456025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((211186209103695723967614713409327124842197241 : Int) * 1000282712388281443729668414402978241 + (741233632412966316100000000000000 : Int) * 25007067809707036093241710360074456025000000) * (25007067809707036093241710360074456025000000 : Int) = (211204739944506048125517213409327124842197241 : Int) * 25007067809707036093241710360074456025000000 * 1000282712388281443729668414402978241 := rfl
  have hBridge21 : ((q11EdgeS000G015082F00U ^ 2) + (q11EdgeS000G015082Y ^ 2)) = N3.frac (211204739944506048125517213409327124842197241) (25007067809707036093241710360074456025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G015082F00LogArgument = N3.frac (211204739944506048125517213409327124842197241) (25007067809707036093241710360074456025000000) := rfl
  have hInt23 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211204739944506048125517213409327124842197241 : Int) * 25007067809707036093241710360074456025000000 = (211204739944506048125517213409327124842197241 : Int) * 25007067809707036093241710360074456025000000 := rfl
  have hBridge26 : ((q11EdgeS000G015082F00U ^ 2) + (q11EdgeS000G015082Y ^ 2)) = q11EdgeS000G015082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G015082F00AtanArgument_exact : q11EdgeS000G015082F00U / q11EdgeS000G015082Y = q11EdgeS000G015082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G015082F00U = N3.frac (14532247214512135595829) (5000706731023829605000) := rfl
  have hBridge2 : q11EdgeS000G015082Y = N3.frac (27225606190000000) (1000141346204765921) := rfl
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (27225606190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14532247214512135595829 : Int) * 1000141346204765921 * (136128030950000000000 : Int) = (14532247214512135595829 : Int) * 5000706731023829605000 * (27225606190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G015082F00U / q11EdgeS000G015082Y) = N3.frac (14532247214512135595829) (136128030950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G015082F00AtanArgument = N3.frac (14532247214512135595829) (136128030950000000000) := rfl
  have hInt10 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14532247214512135595829 : Int) * 136128030950000000000 = (14532247214512135595829 : Int) * 136128030950000000000 := rfl
  have hBridge13 : (q11EdgeS000G015082F00U / q11EdgeS000G015082Y) = q11EdgeS000G015082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G015082F00LogK : Int := 3
def q11EdgeS000G015082F00LogDown : Rat := ((72548885597 : Rat) / 68719476736)
def q11EdgeS000G015082F00LogUp : Rat := ((1160782169553 : Rat) / 1099511627776)
def q11EdgeS000G015082F00LogY : Rat := ((3829408861 : Rat) / 141268362333)
theorem q11EdgeS000G015082F00LogK_exact : logRed q11EdgeS000G015082F00LogArgument = q11EdgeS000G015082F00LogK := by
  have hBridge1 : q11EdgeS000G015082F00LogArgument = N3.frac (211204739944506048125517213409327124842197241) (25007067809707036093241710360074456025000000) := rfl
  have hInt2 : (25007067809707036093241710360074456025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4046595226866902354899754035642293085643639 : Int) * 211204739944506048125517213409327124842197241 + (34176741513827091006352001841046373874983259 : Int) * 25007067809707036093241710360074456025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G015082F00LogArgument.num = (211204739944506048125517213409327124842197241 : Int) ∧ q11EdgeS000G015082F00LogArgument.den = (25007067809707036093241710360074456025000000 : Nat) := N3.canonical hInt2 (-4046595226866902354899754035642293085643639) (34176741513827091006352001841046373874983259) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 211204739944506048125517213409327124842197241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (211204739944506048125517213409327124842197241 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 211204739944506048125517213409327124842197241 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25007067809707036093241710360074456025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25007067809707036093241710360074456025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25007067809707036093241710360074456025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (200056542477656288745933682880595648200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211204739944506048125517213409327124842197241 : Int) * 1 * (200056542477656288745933682880595648200000000 : Int) = (211204739944506048125517213409327124842197241 : Int) * 25007067809707036093241710360074456025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G015082F00LogArgument / pow2z (3 : Int)) = N3.frac (211204739944506048125517213409327124842197241) (200056542477656288745933682880595648200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (200056542477656288745933682880595648200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200056542477656288745933682880595648199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (211204739944506048125517213409327124842197241 : Int) * 3 ≤ (4 : Int) * 200056542477656288745933682880595648200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166611950077107010607183091294401218273408277 rfl
  have hBridge42 : (q11EdgeS000G015082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (200056542477656288745933682880595648200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200056542477656288745933682880595648199999999 rfl
  have hInt45 : (2 : Int) * 200056542477656288745933682880595648200000000 ≤ (211204739944506048125517213409327124842197241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233501134878205566884684274466790078126591723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G015082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G015082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G015082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 211204739944506048125517213409327124842197241 : Int) - (Nat.log2 25007067809707036093241710360074456025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G015082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G015082F00LogDown_exact : rdn (q11EdgeS000G015082F00LogArgument / pow2z q11EdgeS000G015082F00LogK) = q11EdgeS000G015082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G015082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G015082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G015082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F00LogArgument = N3.frac (211204739944506048125517213409327124842197241) (25007067809707036093241710360074456025000000) := rfl
  have hInt10 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200056542477656288745933682880595648200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211204739944506048125517213409327124842197241 : Int) * 1 * (200056542477656288745933682880595648200000000 : Int) = (211204739944506048125517213409327124842197241 : Int) * 25007067809707036093241710360074456025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F00LogArgument / pow2z q11EdgeS000G015082F00LogK) = N3.frac (211204739944506048125517213409327124842197241) (200056542477656288745933682880595648200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200056542477656288745933682880595648200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160782169552 : Int) * 200056542477656288745933682880595648200000000 ≤ (211204739944506048125517213409327124842197241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104900548102963145545464136468511977966166016 rfl
  have hInt18 : (211204739944506048125517213409327124842197241 : Int) * 1099511627776 < ((1160782169552 : Int)+1) * 200056542477656288745933682880595648200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95155994374693143200469546412083670233833983 rfl
  have hBridge19 : (rdn (q11EdgeS000G015082F00LogArgument / pow2z q11EdgeS000G015082F00LogK)) = N3.frac (1160782169552) 1099511627776 := root129_rdn_cert (1160782169552 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G015082F00LogDown = N3.frac (72548885597) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160782169552 : Int) * 68719476736 = (72548885597 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G015082F00LogArgument / pow2z q11EdgeS000G015082F00LogK)) = q11EdgeS000G015082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G015082F00LogUp_exact : rup (q11EdgeS000G015082F00LogArgument / pow2z q11EdgeS000G015082F00LogK) = q11EdgeS000G015082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G015082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G015082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G015082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F00LogArgument = N3.frac (211204739944506048125517213409327124842197241) (25007067809707036093241710360074456025000000) := rfl
  have hInt10 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200056542477656288745933682880595648200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211204739944506048125517213409327124842197241 : Int) * 1 * (200056542477656288745933682880595648200000000 : Int) = (211204739944506048125517213409327124842197241 : Int) * 25007067809707036093241710360074456025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F00LogArgument / pow2z q11EdgeS000G015082F00LogK) = N3.frac (211204739944506048125517213409327124842197241) (200056542477656288745933682880595648200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200056542477656288745933682880595648200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160782169553 : Int)-1) * 200056542477656288745933682880595648200000000 < (211204739944506048125517213409327124842197241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104900548102963145545464136468511977966166015 rfl
  have hInt18 : (211204739944506048125517213409327124842197241 : Int) * 1099511627776 ≤ (1160782169553 : Int) * 200056542477656288745933682880595648200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95155994374693143200469546412083670233833984 rfl
  have hBridge19 : (rup (q11EdgeS000G015082F00LogArgument / pow2z q11EdgeS000G015082F00LogK)) = N3.frac (1160782169553) 1099511627776 := root129_rup_cert (1160782169553 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G015082F00LogUp = N3.frac (1160782169553) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160782169553 : Int) * 1099511627776 = (1160782169553 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G015082F00LogArgument / pow2z q11EdgeS000G015082F00LogK)) = q11EdgeS000G015082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G015082F00LogY_exact : logCoordinate q11EdgeS000G015082F00LogDown = q11EdgeS000G015082F00LogY := by
  have hBridge1 : q11EdgeS000G015082F00LogDown = N3.frac (72548885597) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((72548885597 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (3829408861 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS000G015082F00LogDown - (1 : Rat)) = N3.frac (3829408861) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((72548885597 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (141268362333 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS000G015082F00LogDown + (1 : Rat)) = N3.frac (141268362333) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (141268362333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (141268362333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3829408861 : Int) * 68719476736 * (141268362333 : Int) = (3829408861 : Int) * 68719476736 * (141268362333 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G015082F00LogDown - (1 : Rat)) / (q11EdgeS000G015082F00LogDown + (1 : Rat))) = N3.frac (3829408861) (141268362333) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G015082F00LogDown = ((q11EdgeS000G015082F00LogDown - (1 : Rat)) / (q11EdgeS000G015082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G015082F00LogDown = N3.frac (3829408861) (141268362333) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G015082F00LogY = N3.frac (3829408861) (141268362333) := rfl
  have hInt23 : (141268362333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (141268362333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3829408861 : Int) * 141268362333 = (3829408861 : Int) * 141268362333 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G015082F00LogDown = q11EdgeS000G015082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G015082F00LogH0 : Rat := ((19349764964694804256907636376945807592596882387241587322075384391134802494048197172283784918765828197652919554836 : Rat) / 19345024584031803463809277203594768258683687002733824834521602666319823340875161018535406170386151251231489648855)
def q11EdgeS000G015082F00LogH1 : Rat := ((323258342761826051016877301795643556142944009416385173721512406881590108370817677965301461 : Rat) / 969347433514952493595618359514585600005586512844723030071297741789750307368288996828769695)
def q11EdgeS000G015082F00LogH2 : Rat := ((9719583490597328399417522024745654952733490690285003852102803708576 : Rat) / 48572409033671583882028913167280378171569602589601411077224636297255)
def q11EdgeS000G015082F00LogH3 : Rat := ((69579301245732557585970494233197169268500825 : Rat) / 486776740261087875190409386057570734348601059)
def q11EdgeS000G015082F00LogH4 : Rat := ((2711805327268492013428 : Rat) / 24391583573191722803531)
def q11EdgeS000G015082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G015082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G015082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G015082F00LogP1 : Rat := ((14664372224705317321 : Rat) / 19956750196247773202889)
def q11EdgeS000G015082F00LogP2 : Rat := ((215043812744708777638854456331302617041 : Rat) / 398271878395435534246698588592557873557946321)
def q11EdgeS000G015082F00LogP3 : Rat := ((3153482514708238727678933244572796569723055319475647067161 : Rat) / 7948212387328077362513822154645880064438662241934776358091304121369)
def q11EdgeS000G015082F00LogP4 : Rat := ((46243841399781373301230406697698470507249174465369180185970193450215503595681 : Rat) / 158620489120628589861101186102386734546368702101863768557121448656504595751174563117435041)
def q11EdgeS000G015082F00LogP5 : Rat := ((678136903386631832639981049204477772089549126760860354638168256767981736372834328633315590090601 : Rat) / 3165549477387022384986972633315507533239148782265534972921716799943243819415935439396702827881370204746971033449)
def q11EdgeS000G015082F00LogP6 : Rat := ((9944451970570597083447849681251472928571058098569665037083603587775394146615915233839496786199262691216860844599921 : Rat) / 63174080154075494882360936172336852931706232824134147917486262121841681539791295360256435131180653711862965087953744030782965082434161)
theorem q11EdgeS000G015082F00LogH6_exact : hsum (q11EdgeS000G015082F00LogY ^ 2) 6 0 = q11EdgeS000G015082F00LogH6 := by
  have hBridge1 : q11EdgeS000G015082F00LogY = N3.frac (3829408861) (141268362333) := rfl
  have hInt2 : (141268362333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (141268362333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19956750196247773202889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3829408861 : Int) * (3829408861 : Int) * (19956750196247773202889 : Int) = (14664372224705317321 : Int) * 141268362333 * 141268362333 := rfl
  have hBridge6 : (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogY) = N3.frac (14664372224705317321) (19956750196247773202889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F00LogY ^ 2) = (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogY) := pow_two q11EdgeS000G015082F00LogY
  have hBridge8 : (q11EdgeS000G015082F00LogY ^ 2) = N3.frac (14664372224705317321) (19956750196247773202889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G015082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G015082F00LogH5_exact : hsum (q11EdgeS000G015082F00LogY ^ 2) 5 1 = q11EdgeS000G015082F00LogH5 := by
  have hBridge1 : q11EdgeS000G015082F00LogY = N3.frac (3829408861) (141268362333) := rfl
  have hInt2 : (141268362333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (141268362333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19956750196247773202889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3829408861 : Int) * (3829408861 : Int) * (19956750196247773202889 : Int) = (14664372224705317321 : Int) * 141268362333 * 141268362333 := rfl
  have hBridge6 : (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogY) = N3.frac (14664372224705317321) (19956750196247773202889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F00LogY ^ 2) = (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogY) := pow_two q11EdgeS000G015082F00LogY
  have hBridge8 : (q11EdgeS000G015082F00LogY ^ 2) = N3.frac (14664372224705317321) (19956750196247773202889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (19956750196247773202889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14664372224705317321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19956750196247773202889 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G015082F00LogY ^ 2) * q11EdgeS000G015082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G015082F00LogY ^ 2) * q11EdgeS000G015082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G015082F00LogY ^ 2) * q11EdgeS000G015082F00LogH6)) = q11EdgeS000G015082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082F00LogY ^ 2) 5 0 q11EdgeS000G015082F00LogH6 q11EdgeS000G015082F00LogH5 q11EdgeS000G015082F00LogH6_exact hBridge32
theorem q11EdgeS000G015082F00LogH4_exact : hsum (q11EdgeS000G015082F00LogY ^ 2) 4 2 = q11EdgeS000G015082F00LogH4 := by
  have hBridge1 : q11EdgeS000G015082F00LogY = N3.frac (3829408861) (141268362333) := rfl
  have hInt2 : (141268362333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (141268362333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19956750196247773202889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3829408861 : Int) * (3829408861 : Int) * (19956750196247773202889 : Int) = (14664372224705317321 : Int) * 141268362333 * 141268362333 := rfl
  have hBridge6 : (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogY) = N3.frac (14664372224705317321) (19956750196247773202889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F00LogY ^ 2) = (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogY) := pow_two q11EdgeS000G015082F00LogY
  have hBridge8 : (q11EdgeS000G015082F00LogY ^ 2) = N3.frac (14664372224705317321) (19956750196247773202889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F00LogH4 = N3.frac (2711805327268492013428) (24391583573191722803531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (19956750196247773202889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (219524252158725505231779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14664372224705317321 : Int) * (1 : Int) * (219524252158725505231779 : Int) = (14664372224705317321 : Int) * 19956750196247773202889 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G015082F00LogY ^ 2) * q11EdgeS000G015082F00LogH5) = N3.frac (14664372224705317321) (219524252158725505231779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (219524252158725505231779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24391583573191722803531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 219524252158725505231779 + (14664372224705317321 : Int) * 9) * (24391583573191722803531 : Int) = (2711805327268492013428 : Int) * 9 * 219524252158725505231779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G015082F00LogY ^ 2) * q11EdgeS000G015082F00LogH5)) = N3.frac (2711805327268492013428) (24391583573191722803531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24391583573191722803531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24391583573191722803531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2711805327268492013428 : Int) * 24391583573191722803531 = (2711805327268492013428 : Int) * 24391583573191722803531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G015082F00LogY ^ 2) * q11EdgeS000G015082F00LogH5)) = q11EdgeS000G015082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082F00LogY ^ 2) 4 1 q11EdgeS000G015082F00LogH5 q11EdgeS000G015082F00LogH4 q11EdgeS000G015082F00LogH5_exact hBridge32
theorem q11EdgeS000G015082F00LogH3_exact : hsum (q11EdgeS000G015082F00LogY ^ 2) 3 3 = q11EdgeS000G015082F00LogH3 := by
  have hBridge1 : q11EdgeS000G015082F00LogY = N3.frac (3829408861) (141268362333) := rfl
  have hInt2 : (141268362333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (141268362333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19956750196247773202889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3829408861 : Int) * (3829408861 : Int) * (19956750196247773202889 : Int) = (14664372224705317321 : Int) * 141268362333 * 141268362333 := rfl
  have hBridge6 : (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogY) = N3.frac (14664372224705317321) (19956750196247773202889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F00LogY ^ 2) = (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogY) := pow_two q11EdgeS000G015082F00LogY
  have hBridge8 : (q11EdgeS000G015082F00LogY ^ 2) = N3.frac (14664372224705317321) (19956750196247773202889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F00LogH3 = N3.frac (69579301245732557585970494233197169268500825) (486776740261087875190409386057570734348601059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082F00LogH4 = N3.frac (2711805327268492013428) (24391583573191722803531) := rfl
  have hInt19 : (19956750196247773202889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24391583573191722803531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (486776740261087875190409386057570734348601059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14664372224705317321 : Int) * (2711805327268492013428 : Int) * (486776740261087875190409386057570734348601059 : Int) = (39766922720003987340581939258492932986388 : Int) * 19956750196247773202889 * 24391583573191722803531 := rfl
  have hBridge23 : ((q11EdgeS000G015082F00LogY ^ 2) * q11EdgeS000G015082F00LogH4) = N3.frac (39766922720003987340581939258492932986388) (486776740261087875190409386057570734348601059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (486776740261087875190409386057570734348601059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (486776740261087875190409386057570734348601059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 486776740261087875190409386057570734348601059 + (39766922720003987340581939258492932986388 : Int) * 7) * (486776740261087875190409386057570734348601059 : Int) = (69579301245732557585970494233197169268500825 : Int) * 7 * 486776740261087875190409386057570734348601059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G015082F00LogY ^ 2) * q11EdgeS000G015082F00LogH4)) = N3.frac (69579301245732557585970494233197169268500825) (486776740261087875190409386057570734348601059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (486776740261087875190409386057570734348601059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (486776740261087875190409386057570734348601059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (69579301245732557585970494233197169268500825 : Int) * 486776740261087875190409386057570734348601059 = (69579301245732557585970494233197169268500825 : Int) * 486776740261087875190409386057570734348601059 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G015082F00LogY ^ 2) * q11EdgeS000G015082F00LogH4)) = q11EdgeS000G015082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082F00LogY ^ 2) 3 2 q11EdgeS000G015082F00LogH4 q11EdgeS000G015082F00LogH3 q11EdgeS000G015082F00LogH4_exact hBridge32
theorem q11EdgeS000G015082F00LogH2_exact : hsum (q11EdgeS000G015082F00LogY ^ 2) 2 4 = q11EdgeS000G015082F00LogH2 := by
  have hBridge1 : q11EdgeS000G015082F00LogY = N3.frac (3829408861) (141268362333) := rfl
  have hInt2 : (141268362333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (141268362333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19956750196247773202889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3829408861 : Int) * (3829408861 : Int) * (19956750196247773202889 : Int) = (14664372224705317321 : Int) * 141268362333 * 141268362333 := rfl
  have hBridge6 : (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogY) = N3.frac (14664372224705317321) (19956750196247773202889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F00LogY ^ 2) = (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogY) := pow_two q11EdgeS000G015082F00LogY
  have hBridge8 : (q11EdgeS000G015082F00LogY ^ 2) = N3.frac (14664372224705317321) (19956750196247773202889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F00LogH2 = N3.frac (9719583490597328399417522024745654952733490690285003852102803708576) (48572409033671583882028913167280378171569602589601411077224636297255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082F00LogH3 = N3.frac (69579301245732557585970494233197169268500825) (486776740261087875190409386057570734348601059) := rfl
  have hInt19 : (19956750196247773202889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (486776740261087875190409386057570734348601059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9714481806734316776405782633456075634313920517920282215444927259451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14664372224705317321 : Int) * (69579301245732557585970494233197169268500825 : Int) * (9714481806734316776405782633456075634313920517920282215444927259451 : Int) = (1020336772602324602347878257915863683914034472944327331575289825 : Int) * 19956750196247773202889 * 486776740261087875190409386057570734348601059 := rfl
  have hBridge23 : ((q11EdgeS000G015082F00LogY ^ 2) * q11EdgeS000G015082F00LogH3) = N3.frac (1020336772602324602347878257915863683914034472944327331575289825) (9714481806734316776405782633456075634313920517920282215444927259451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9714481806734316776405782633456075634313920517920282215444927259451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48572409033671583882028913167280378171569602589601411077224636297255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9714481806734316776405782633456075634313920517920282215444927259451 + (1020336772602324602347878257915863683914034472944327331575289825 : Int) * 5) * (48572409033671583882028913167280378171569602589601411077224636297255 : Int) = (9719583490597328399417522024745654952733490690285003852102803708576 : Int) * 5 * 9714481806734316776405782633456075634313920517920282215444927259451 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G015082F00LogY ^ 2) * q11EdgeS000G015082F00LogH3)) = N3.frac (9719583490597328399417522024745654952733490690285003852102803708576) (48572409033671583882028913167280378171569602589601411077224636297255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48572409033671583882028913167280378171569602589601411077224636297255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48572409033671583882028913167280378171569602589601411077224636297255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9719583490597328399417522024745654952733490690285003852102803708576 : Int) * 48572409033671583882028913167280378171569602589601411077224636297255 = (9719583490597328399417522024745654952733490690285003852102803708576 : Int) * 48572409033671583882028913167280378171569602589601411077224636297255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G015082F00LogY ^ 2) * q11EdgeS000G015082F00LogH3)) = q11EdgeS000G015082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082F00LogY ^ 2) 2 3 q11EdgeS000G015082F00LogH3 q11EdgeS000G015082F00LogH2 q11EdgeS000G015082F00LogH3_exact hBridge32
theorem q11EdgeS000G015082F00LogH1_exact : hsum (q11EdgeS000G015082F00LogY ^ 2) 1 5 = q11EdgeS000G015082F00LogH1 := by
  have hBridge1 : q11EdgeS000G015082F00LogY = N3.frac (3829408861) (141268362333) := rfl
  have hInt2 : (141268362333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (141268362333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19956750196247773202889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3829408861 : Int) * (3829408861 : Int) * (19956750196247773202889 : Int) = (14664372224705317321 : Int) * 141268362333 * 141268362333 := rfl
  have hBridge6 : (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogY) = N3.frac (14664372224705317321) (19956750196247773202889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F00LogY ^ 2) = (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogY) := pow_two q11EdgeS000G015082F00LogY
  have hBridge8 : (q11EdgeS000G015082F00LogY ^ 2) = N3.frac (14664372224705317321) (19956750196247773202889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F00LogH1 = N3.frac (323258342761826051016877301795643556142944009416385173721512406881590108370817677965301461) (969347433514952493595618359514585600005586512844723030071297741789750307368288996828769695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082F00LogH2 = N3.frac (9719583490597328399417522024745654952733490690285003852102803708576) (48572409033671583882028913167280378171569602589601411077224636297255) := rfl
  have hInt19 : (19956750196247773202889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48572409033671583882028913167280378171569602589601411077224636297255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (969347433514952493595618359514585600005586512844723030071297741789750307368288996828769695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14664372224705317321 : Int) * (9719583490597328399417522024745654952733490690285003852102803708576 : Int) * (969347433514952493595618359514585600005586512844723030071297741789750307368288996828769695 : Int) = (142531590175219818337848624115022807748505134810830364413159618340005914721345689044896 : Int) * 19956750196247773202889 * 48572409033671583882028913167280378171569602589601411077224636297255 := rfl
  have hBridge23 : ((q11EdgeS000G015082F00LogY ^ 2) * q11EdgeS000G015082F00LogH2) = N3.frac (142531590175219818337848624115022807748505134810830364413159618340005914721345689044896) (969347433514952493595618359514585600005586512844723030071297741789750307368288996828769695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (969347433514952493595618359514585600005586512844723030071297741789750307368288996828769695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (969347433514952493595618359514585600005586512844723030071297741789750307368288996828769695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 969347433514952493595618359514585600005586512844723030071297741789750307368288996828769695 + (142531590175219818337848624115022807748505134810830364413159618340005914721345689044896 : Int) * 3) * (969347433514952493595618359514585600005586512844723030071297741789750307368288996828769695 : Int) = (323258342761826051016877301795643556142944009416385173721512406881590108370817677965301461 : Int) * 3 * 969347433514952493595618359514585600005586512844723030071297741789750307368288996828769695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G015082F00LogY ^ 2) * q11EdgeS000G015082F00LogH2)) = N3.frac (323258342761826051016877301795643556142944009416385173721512406881590108370817677965301461) (969347433514952493595618359514585600005586512844723030071297741789750307368288996828769695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (969347433514952493595618359514585600005586512844723030071297741789750307368288996828769695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (969347433514952493595618359514585600005586512844723030071297741789750307368288996828769695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (323258342761826051016877301795643556142944009416385173721512406881590108370817677965301461 : Int) * 969347433514952493595618359514585600005586512844723030071297741789750307368288996828769695 = (323258342761826051016877301795643556142944009416385173721512406881590108370817677965301461 : Int) * 969347433514952493595618359514585600005586512844723030071297741789750307368288996828769695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G015082F00LogY ^ 2) * q11EdgeS000G015082F00LogH2)) = q11EdgeS000G015082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082F00LogY ^ 2) 1 4 q11EdgeS000G015082F00LogH2 q11EdgeS000G015082F00LogH1 q11EdgeS000G015082F00LogH2_exact hBridge32
theorem q11EdgeS000G015082F00LogH0_exact : hsum (q11EdgeS000G015082F00LogY ^ 2) 0 6 = q11EdgeS000G015082F00LogH0 := by
  have hBridge1 : q11EdgeS000G015082F00LogY = N3.frac (3829408861) (141268362333) := rfl
  have hInt2 : (141268362333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (141268362333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19956750196247773202889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3829408861 : Int) * (3829408861 : Int) * (19956750196247773202889 : Int) = (14664372224705317321 : Int) * 141268362333 * 141268362333 := rfl
  have hBridge6 : (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogY) = N3.frac (14664372224705317321) (19956750196247773202889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F00LogY ^ 2) = (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogY) := pow_two q11EdgeS000G015082F00LogY
  have hBridge8 : (q11EdgeS000G015082F00LogY ^ 2) = N3.frac (14664372224705317321) (19956750196247773202889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F00LogH0 = N3.frac (19349764964694804256907636376945807592596882387241587322075384391134802494048197172283784918765828197652919554836) (19345024584031803463809277203594768258683687002733824834521602666319823340875161018535406170386151251231489648855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082F00LogH1 = N3.frac (323258342761826051016877301795643556142944009416385173721512406881590108370817677965301461) (969347433514952493595618359514585600005586512844723030071297741789750307368288996828769695) := rfl
  have hInt19 : (19956750196247773202889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (969347433514952493595618359514585600005586512844723030071297741789750307368288996828769695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19345024584031803463809277203594768258683687002733824834521602666319823340875161018535406170386151251231489648855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14664372224705317321 : Int) * (323258342761826051016877301795643556142944009416385173721512406881590108370817677965301461 : Int) * (19345024584031803463809277203594768258683687002733824834521602666319823340875161018535406170386151251231489648855 : Int) = (4740380663000793098359173351039333913195384507762487553781724814979153173036153748378748379676946421429905981 : Int) * 19956750196247773202889 * 969347433514952493595618359514585600005586512844723030071297741789750307368288996828769695 := rfl
  have hBridge23 : ((q11EdgeS000G015082F00LogY ^ 2) * q11EdgeS000G015082F00LogH1) = N3.frac (4740380663000793098359173351039333913195384507762487553781724814979153173036153748378748379676946421429905981) (19345024584031803463809277203594768258683687002733824834521602666319823340875161018535406170386151251231489648855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19345024584031803463809277203594768258683687002733824834521602666319823340875161018535406170386151251231489648855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19345024584031803463809277203594768258683687002733824834521602666319823340875161018535406170386151251231489648855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19345024584031803463809277203594768258683687002733824834521602666319823340875161018535406170386151251231489648855 + (4740380663000793098359173351039333913195384507762487553781724814979153173036153748378748379676946421429905981 : Int) * 1) * (19345024584031803463809277203594768258683687002733824834521602666319823340875161018535406170386151251231489648855 : Int) = (19349764964694804256907636376945807592596882387241587322075384391134802494048197172283784918765828197652919554836 : Int) * 1 * 19345024584031803463809277203594768258683687002733824834521602666319823340875161018535406170386151251231489648855 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G015082F00LogY ^ 2) * q11EdgeS000G015082F00LogH1)) = N3.frac (19349764964694804256907636376945807592596882387241587322075384391134802494048197172283784918765828197652919554836) (19345024584031803463809277203594768258683687002733824834521602666319823340875161018535406170386151251231489648855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19345024584031803463809277203594768258683687002733824834521602666319823340875161018535406170386151251231489648855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19345024584031803463809277203594768258683687002733824834521602666319823340875161018535406170386151251231489648855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19349764964694804256907636376945807592596882387241587322075384391134802494048197172283784918765828197652919554836 : Int) * 19345024584031803463809277203594768258683687002733824834521602666319823340875161018535406170386151251231489648855 = (19349764964694804256907636376945807592596882387241587322075384391134802494048197172283784918765828197652919554836 : Int) * 19345024584031803463809277203594768258683687002733824834521602666319823340875161018535406170386151251231489648855 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G015082F00LogY ^ 2) * q11EdgeS000G015082F00LogH1)) = q11EdgeS000G015082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082F00LogY ^ 2) 0 5 q11EdgeS000G015082F00LogH1 q11EdgeS000G015082F00LogH0 q11EdgeS000G015082F00LogH1_exact hBridge32
theorem q11EdgeS000G015082F00LogP0_exact : (q11EdgeS000G015082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G015082F00LogP0 := by
  have hBridge1 : q11EdgeS000G015082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G015082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G015082F00LogP1_exact : (q11EdgeS000G015082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G015082F00LogP1 := by
  have hBridge1 : q11EdgeS000G015082F00LogP1 = N3.frac (14664372224705317321) (19956750196247773202889) := rfl
  have hBridge2 : q11EdgeS000G015082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G015082F00LogY = N3.frac (3829408861) (141268362333) := rfl
  have hInt4 : (141268362333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141268362333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19956750196247773202889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3829408861 : Int) * (3829408861 : Int) * (19956750196247773202889 : Int) = (14664372224705317321 : Int) * 141268362333 * 141268362333 := rfl
  have hBridge8 : (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogY) = N3.frac (14664372224705317321) (19956750196247773202889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F00LogY ^ 2) = (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogY) := pow_two q11EdgeS000G015082F00LogY
  have hBridge10 : (q11EdgeS000G015082F00LogY ^ 2) = N3.frac (14664372224705317321) (19956750196247773202889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19956750196247773202889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19956750196247773202889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (14664372224705317321 : Int) * (19956750196247773202889 : Int) = (14664372224705317321 : Int) * 1 * 19956750196247773202889 := rfl
  have hBridge15 : (q11EdgeS000G015082F00LogP0 * (q11EdgeS000G015082F00LogY ^ 2)) = N3.frac (14664372224705317321) (19956750196247773202889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19956750196247773202889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19956750196247773202889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14664372224705317321 : Int) * 19956750196247773202889 = (14664372224705317321 : Int) * 19956750196247773202889 := rfl
  have hBridge19 : (q11EdgeS000G015082F00LogP0 * (q11EdgeS000G015082F00LogY ^ 2)) = q11EdgeS000G015082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F00LogY ^ 2) 0 q11EdgeS000G015082F00LogP0 q11EdgeS000G015082F00LogP1 q11EdgeS000G015082F00LogP0_exact hBridge19
theorem q11EdgeS000G015082F00LogP2_exact : (q11EdgeS000G015082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G015082F00LogP2 := by
  have hBridge1 : q11EdgeS000G015082F00LogP2 = N3.frac (215043812744708777638854456331302617041) (398271878395435534246698588592557873557946321) := rfl
  have hBridge2 : q11EdgeS000G015082F00LogP1 = N3.frac (14664372224705317321) (19956750196247773202889) := rfl
  have hBridge3 : q11EdgeS000G015082F00LogY = N3.frac (3829408861) (141268362333) := rfl
  have hInt4 : (141268362333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141268362333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19956750196247773202889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3829408861 : Int) * (3829408861 : Int) * (19956750196247773202889 : Int) = (14664372224705317321 : Int) * 141268362333 * 141268362333 := rfl
  have hBridge8 : (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogY) = N3.frac (14664372224705317321) (19956750196247773202889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F00LogY ^ 2) = (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogY) := pow_two q11EdgeS000G015082F00LogY
  have hBridge10 : (q11EdgeS000G015082F00LogY ^ 2) = N3.frac (14664372224705317321) (19956750196247773202889) := hBridge9.trans hBridge8
  have hInt11 : (19956750196247773202889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19956750196247773202889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (398271878395435534246698588592557873557946321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14664372224705317321 : Int) * (14664372224705317321 : Int) * (398271878395435534246698588592557873557946321 : Int) = (215043812744708777638854456331302617041 : Int) * 19956750196247773202889 * 19956750196247773202889 := rfl
  have hBridge15 : (q11EdgeS000G015082F00LogP1 * (q11EdgeS000G015082F00LogY ^ 2)) = N3.frac (215043812744708777638854456331302617041) (398271878395435534246698588592557873557946321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (398271878395435534246698588592557873557946321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (398271878395435534246698588592557873557946321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (215043812744708777638854456331302617041 : Int) * 398271878395435534246698588592557873557946321 = (215043812744708777638854456331302617041 : Int) * 398271878395435534246698588592557873557946321 := rfl
  have hBridge19 : (q11EdgeS000G015082F00LogP1 * (q11EdgeS000G015082F00LogY ^ 2)) = q11EdgeS000G015082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F00LogY ^ 2) 1 q11EdgeS000G015082F00LogP1 q11EdgeS000G015082F00LogP2 q11EdgeS000G015082F00LogP1_exact hBridge19
theorem q11EdgeS000G015082F00LogP3_exact : (q11EdgeS000G015082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G015082F00LogP3 := by
  have hBridge1 : q11EdgeS000G015082F00LogP3 = N3.frac (3153482514708238727678933244572796569723055319475647067161) (7948212387328077362513822154645880064438662241934776358091304121369) := rfl
  have hBridge2 : q11EdgeS000G015082F00LogP2 = N3.frac (215043812744708777638854456331302617041) (398271878395435534246698588592557873557946321) := rfl
  have hBridge3 : q11EdgeS000G015082F00LogY = N3.frac (3829408861) (141268362333) := rfl
  have hInt4 : (141268362333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141268362333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19956750196247773202889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3829408861 : Int) * (3829408861 : Int) * (19956750196247773202889 : Int) = (14664372224705317321 : Int) * 141268362333 * 141268362333 := rfl
  have hBridge8 : (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogY) = N3.frac (14664372224705317321) (19956750196247773202889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F00LogY ^ 2) = (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogY) := pow_two q11EdgeS000G015082F00LogY
  have hBridge10 : (q11EdgeS000G015082F00LogY ^ 2) = N3.frac (14664372224705317321) (19956750196247773202889) := hBridge9.trans hBridge8
  have hInt11 : (398271878395435534246698588592557873557946321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19956750196247773202889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7948212387328077362513822154645880064438662241934776358091304121369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (215043812744708777638854456331302617041 : Int) * (14664372224705317321 : Int) * (7948212387328077362513822154645880064438662241934776358091304121369 : Int) = (3153482514708238727678933244572796569723055319475647067161 : Int) * 398271878395435534246698588592557873557946321 * 19956750196247773202889 := rfl
  have hBridge15 : (q11EdgeS000G015082F00LogP2 * (q11EdgeS000G015082F00LogY ^ 2)) = N3.frac (3153482514708238727678933244572796569723055319475647067161) (7948212387328077362513822154645880064438662241934776358091304121369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7948212387328077362513822154645880064438662241934776358091304121369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7948212387328077362513822154645880064438662241934776358091304121369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3153482514708238727678933244572796569723055319475647067161 : Int) * 7948212387328077362513822154645880064438662241934776358091304121369 = (3153482514708238727678933244572796569723055319475647067161 : Int) * 7948212387328077362513822154645880064438662241934776358091304121369 := rfl
  have hBridge19 : (q11EdgeS000G015082F00LogP2 * (q11EdgeS000G015082F00LogY ^ 2)) = q11EdgeS000G015082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F00LogY ^ 2) 2 q11EdgeS000G015082F00LogP2 q11EdgeS000G015082F00LogP3 q11EdgeS000G015082F00LogP2_exact hBridge19
theorem q11EdgeS000G015082F00LogP4_exact : (q11EdgeS000G015082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G015082F00LogP4 := by
  have hBridge1 : q11EdgeS000G015082F00LogP4 = N3.frac (46243841399781373301230406697698470507249174465369180185970193450215503595681) (158620489120628589861101186102386734546368702101863768557121448656504595751174563117435041) := rfl
  have hBridge2 : q11EdgeS000G015082F00LogP3 = N3.frac (3153482514708238727678933244572796569723055319475647067161) (7948212387328077362513822154645880064438662241934776358091304121369) := rfl
  have hBridge3 : q11EdgeS000G015082F00LogY = N3.frac (3829408861) (141268362333) := rfl
  have hInt4 : (141268362333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141268362333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19956750196247773202889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3829408861 : Int) * (3829408861 : Int) * (19956750196247773202889 : Int) = (14664372224705317321 : Int) * 141268362333 * 141268362333 := rfl
  have hBridge8 : (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogY) = N3.frac (14664372224705317321) (19956750196247773202889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F00LogY ^ 2) = (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogY) := pow_two q11EdgeS000G015082F00LogY
  have hBridge10 : (q11EdgeS000G015082F00LogY ^ 2) = N3.frac (14664372224705317321) (19956750196247773202889) := hBridge9.trans hBridge8
  have hInt11 : (7948212387328077362513822154645880064438662241934776358091304121369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19956750196247773202889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (158620489120628589861101186102386734546368702101863768557121448656504595751174563117435041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3153482514708238727678933244572796569723055319475647067161 : Int) * (14664372224705317321 : Int) * (158620489120628589861101186102386734546368702101863768557121448656504595751174563117435041 : Int) = (46243841399781373301230406697698470507249174465369180185970193450215503595681 : Int) * 7948212387328077362513822154645880064438662241934776358091304121369 * 19956750196247773202889 := rfl
  have hBridge15 : (q11EdgeS000G015082F00LogP3 * (q11EdgeS000G015082F00LogY ^ 2)) = N3.frac (46243841399781373301230406697698470507249174465369180185970193450215503595681) (158620489120628589861101186102386734546368702101863768557121448656504595751174563117435041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (158620489120628589861101186102386734546368702101863768557121448656504595751174563117435041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (158620489120628589861101186102386734546368702101863768557121448656504595751174563117435041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46243841399781373301230406697698470507249174465369180185970193450215503595681 : Int) * 158620489120628589861101186102386734546368702101863768557121448656504595751174563117435041 = (46243841399781373301230406697698470507249174465369180185970193450215503595681 : Int) * 158620489120628589861101186102386734546368702101863768557121448656504595751174563117435041 := rfl
  have hBridge19 : (q11EdgeS000G015082F00LogP3 * (q11EdgeS000G015082F00LogY ^ 2)) = q11EdgeS000G015082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F00LogY ^ 2) 3 q11EdgeS000G015082F00LogP3 q11EdgeS000G015082F00LogP4 q11EdgeS000G015082F00LogP3_exact hBridge19
theorem q11EdgeS000G015082F00LogP5_exact : (q11EdgeS000G015082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G015082F00LogP5 := by
  have hBridge1 : q11EdgeS000G015082F00LogP5 = N3.frac (678136903386631832639981049204477772089549126760860354638168256767981736372834328633315590090601) (3165549477387022384986972633315507533239148782265534972921716799943243819415935439396702827881370204746971033449) := rfl
  have hBridge2 : q11EdgeS000G015082F00LogP4 = N3.frac (46243841399781373301230406697698470507249174465369180185970193450215503595681) (158620489120628589861101186102386734546368702101863768557121448656504595751174563117435041) := rfl
  have hBridge3 : q11EdgeS000G015082F00LogY = N3.frac (3829408861) (141268362333) := rfl
  have hInt4 : (141268362333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141268362333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19956750196247773202889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3829408861 : Int) * (3829408861 : Int) * (19956750196247773202889 : Int) = (14664372224705317321 : Int) * 141268362333 * 141268362333 := rfl
  have hBridge8 : (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogY) = N3.frac (14664372224705317321) (19956750196247773202889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F00LogY ^ 2) = (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogY) := pow_two q11EdgeS000G015082F00LogY
  have hBridge10 : (q11EdgeS000G015082F00LogY ^ 2) = N3.frac (14664372224705317321) (19956750196247773202889) := hBridge9.trans hBridge8
  have hInt11 : (158620489120628589861101186102386734546368702101863768557121448656504595751174563117435041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19956750196247773202889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3165549477387022384986972633315507533239148782265534972921716799943243819415935439396702827881370204746971033449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46243841399781373301230406697698470507249174465369180185970193450215503595681 : Int) * (14664372224705317321 : Int) * (3165549477387022384986972633315507533239148782265534972921716799943243819415935439396702827881370204746971033449 : Int) = (678136903386631832639981049204477772089549126760860354638168256767981736372834328633315590090601 : Int) * 158620489120628589861101186102386734546368702101863768557121448656504595751174563117435041 * 19956750196247773202889 := rfl
  have hBridge15 : (q11EdgeS000G015082F00LogP4 * (q11EdgeS000G015082F00LogY ^ 2)) = N3.frac (678136903386631832639981049204477772089549126760860354638168256767981736372834328633315590090601) (3165549477387022384986972633315507533239148782265534972921716799943243819415935439396702827881370204746971033449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3165549477387022384986972633315507533239148782265534972921716799943243819415935439396702827881370204746971033449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3165549477387022384986972633315507533239148782265534972921716799943243819415935439396702827881370204746971033449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (678136903386631832639981049204477772089549126760860354638168256767981736372834328633315590090601 : Int) * 3165549477387022384986972633315507533239148782265534972921716799943243819415935439396702827881370204746971033449 = (678136903386631832639981049204477772089549126760860354638168256767981736372834328633315590090601 : Int) * 3165549477387022384986972633315507533239148782265534972921716799943243819415935439396702827881370204746971033449 := rfl
  have hBridge19 : (q11EdgeS000G015082F00LogP4 * (q11EdgeS000G015082F00LogY ^ 2)) = q11EdgeS000G015082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F00LogY ^ 2) 4 q11EdgeS000G015082F00LogP4 q11EdgeS000G015082F00LogP5 q11EdgeS000G015082F00LogP4_exact hBridge19
theorem q11EdgeS000G015082F00LogP6_exact : (q11EdgeS000G015082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G015082F00LogP6 := by
  have hBridge1 : q11EdgeS000G015082F00LogP6 = N3.frac (9944451970570597083447849681251472928571058098569665037083603587775394146615915233839496786199262691216860844599921) (63174080154075494882360936172336852931706232824134147917486262121841681539791295360256435131180653711862965087953744030782965082434161) := rfl
  have hBridge2 : q11EdgeS000G015082F00LogP5 = N3.frac (678136903386631832639981049204477772089549126760860354638168256767981736372834328633315590090601) (3165549477387022384986972633315507533239148782265534972921716799943243819415935439396702827881370204746971033449) := rfl
  have hBridge3 : q11EdgeS000G015082F00LogY = N3.frac (3829408861) (141268362333) := rfl
  have hInt4 : (141268362333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141268362333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19956750196247773202889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3829408861 : Int) * (3829408861 : Int) * (19956750196247773202889 : Int) = (14664372224705317321 : Int) * 141268362333 * 141268362333 := rfl
  have hBridge8 : (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogY) = N3.frac (14664372224705317321) (19956750196247773202889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F00LogY ^ 2) = (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogY) := pow_two q11EdgeS000G015082F00LogY
  have hBridge10 : (q11EdgeS000G015082F00LogY ^ 2) = N3.frac (14664372224705317321) (19956750196247773202889) := hBridge9.trans hBridge8
  have hInt11 : (3165549477387022384986972633315507533239148782265534972921716799943243819415935439396702827881370204746971033449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19956750196247773202889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63174080154075494882360936172336852931706232824134147917486262121841681539791295360256435131180653711862965087953744030782965082434161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (678136903386631832639981049204477772089549126760860354638168256767981736372834328633315590090601 : Int) * (14664372224705317321 : Int) * (63174080154075494882360936172336852931706232824134147917486262121841681539791295360256435131180653711862965087953744030782965082434161 : Int) = (9944451970570597083447849681251472928571058098569665037083603587775394146615915233839496786199262691216860844599921 : Int) * 3165549477387022384986972633315507533239148782265534972921716799943243819415935439396702827881370204746971033449 * 19956750196247773202889 := rfl
  have hBridge15 : (q11EdgeS000G015082F00LogP5 * (q11EdgeS000G015082F00LogY ^ 2)) = N3.frac (9944451970570597083447849681251472928571058098569665037083603587775394146615915233839496786199262691216860844599921) (63174080154075494882360936172336852931706232824134147917486262121841681539791295360256435131180653711862965087953744030782965082434161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63174080154075494882360936172336852931706232824134147917486262121841681539791295360256435131180653711862965087953744030782965082434161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63174080154075494882360936172336852931706232824134147917486262121841681539791295360256435131180653711862965087953744030782965082434161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9944451970570597083447849681251472928571058098569665037083603587775394146615915233839496786199262691216860844599921 : Int) * 63174080154075494882360936172336852931706232824134147917486262121841681539791295360256435131180653711862965087953744030782965082434161 = (9944451970570597083447849681251472928571058098569665037083603587775394146615915233839496786199262691216860844599921 : Int) * 63174080154075494882360936172336852931706232824134147917486262121841681539791295360256435131180653711862965087953744030782965082434161 := rfl
  have hBridge19 : (q11EdgeS000G015082F00LogP5 * (q11EdgeS000G015082F00LogY ^ 2)) = q11EdgeS000G015082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F00LogY ^ 2) 5 q11EdgeS000G015082F00LogP5 q11EdgeS000G015082F00LogP6 q11EdgeS000G015082F00LogP5_exact hBridge19
def q11EdgeS000G015082F00LogPositive : QI := ⟨((146624651375 : Rat) / 68719476736), ((1172997211001 : Rat) / 549755813888)⟩
theorem q11EdgeS000G015082F00LogPositive_exact : logPos q11EdgeS000G015082F00LogArgument q11EdgeS000G015082F00LogK = q11EdgeS000G015082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G015082F00LogArgument q11EdgeS000G015082F00LogK q11EdgeS000G015082F00LogDown q11EdgeS000G015082F00LogUp q11EdgeS000G015082F00LogY q11EdgeS000G015082F00LogH0 q11EdgeS000G015082F00LogP6 q11EdgeS000G015082F00LogPositive
    q11EdgeS000G015082F00LogDown_exact q11EdgeS000G015082F00LogUp_exact q11EdgeS000G015082F00LogY_exact q11EdgeS000G015082F00LogH0_exact q11EdgeS000G015082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082F00LogDown = N3.frac (72548885597) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G015082F00LogUp = N3.frac (1160782169553) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G015082F00LogY = N3.frac (3829408861) (141268362333) := rfl
  have hBridge7 : q11EdgeS000G015082F00LogH0 = N3.frac (19349764964694804256907636376945807592596882387241587322075384391134802494048197172283784918765828197652919554836) (19345024584031803463809277203594768258683687002733824834521602666319823340875161018535406170386151251231489648855) := rfl
  have hBridge8 : q11EdgeS000G015082F00LogP6 = N3.frac (9944451970570597083447849681251472928571058098569665037083603587775394146615915233839496786199262691216860844599921) (63174080154075494882360936172336852931706232824134147917486262121841681539791295360256435131180653711862965087953744030782965082434161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (72548885597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72548885596 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G015082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (141268362333 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141268362332 rfl
  have hInt15 : (0 : Int) * 141268362333 ≤ (3829408861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3829408861 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G015082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (141268362333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19345024584031803463809277203594768258683687002733824834521602666319823340875161018535406170386151251231489648855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2732839942277797417720853424404262732470894569138564728278151532181527699379302816086177087867434749484311392173787078578715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3829408861 : Int) * (19349764964694804256907636376945807592596882387241587322075384391134802494048197172283784918765828197652919554836 : Int) * (2732839942277797417720853424404262732470894569138564728278151532181527699379302816086177087867434749484311392173787078578715 : Int) = (74098161414069635582062623200442211711891579414677767838860737897392702516193066012618669574540027684095749545809153801796 : Int) * 141268362333 * 19345024584031803463809277203594768258683687002733824834521602666319823340875161018535406170386151251231489648855 := rfl
  have hBridge21 : (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogH0) = N3.frac (74098161414069635582062623200442211711891579414677767838860737897392702516193066012618669574540027684095749545809153801796) (2732839942277797417720853424404262732470894569138564728278151532181527699379302816086177087867434749484311392173787078578715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2732839942277797417720853424404262732470894569138564728278151532181527699379302816086177087867434749484311392173787078578715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2732839942277797417720853424404262732470894569138564728278151532181527699379302816086177087867434749484311392173787078578715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (74098161414069635582062623200442211711891579414677767838860737897392702516193066012618669574540027684095749545809153801796 : Int) * (2732839942277797417720853424404262732470894569138564728278151532181527699379302816086177087867434749484311392173787078578715 : Int) = (148196322828139271164125246400884423423783158829355535677721475794785405032386132025237339149080055368191499091618307603592 : Int) * 1 * 2732839942277797417720853424404262732470894569138564728278151532181527699379302816086177087867434749484311392173787078578715 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogH0)) = N3.frac (148196322828139271164125246400884423423783158829355535677721475794785405032386132025237339149080055368191499091618307603592) (2732839942277797417720853424404262732470894569138564728278151532181527699379302816086177087867434749484311392173787078578715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (141268362333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (63174080154075494882360936172336852931706232824134147917486262121841681539791295360256435131180653711862965087953744030782965082434161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8924498845259921477677651941678768671285209402514240675005666663978144061025234070152127845906538974647258732488778725284583816949396269764857613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3829408861 : Int) * (9944451970570597083447849681251472928571058098569665037083603587775394146615915233839496786199262691216860844599921 : Int) * (8924498845259921477677651941678768671285209402514240675005666663978144061025234070152127845906538974647258732488778725284583816949396269764857613 : Int) = (38081372493891955697415952000780416001971629950808486718809845176838485622818518960089856044852479061412553790914881477299981 : Int) * 141268362333 * 63174080154075494882360936172336852931706232824134147917486262121841681539791295360256435131180653711862965087953744030782965082434161 := rfl
  have hBridge31 : (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogP6) = N3.frac (38081372493891955697415952000780416001971629950808486718809845176838485622818518960089856044852479061412553790914881477299981) (8924498845259921477677651941678768671285209402514240675005666663978144061025234070152127845906538974647258732488778725284583816949396269764857613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (141268362333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (141268362333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (19956750196247773202889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3829408861 : Int) * (3829408861 : Int) * (19956750196247773202889 : Int) = (14664372224705317321 : Int) * 141268362333 * 141268362333 := rfl
  have hBridge36 : (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogY) = N3.frac (14664372224705317321) (19956750196247773202889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G015082F00LogY ^ 2) = (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogY) := pow_two q11EdgeS000G015082F00LogY
  have hBridge38 : (q11EdgeS000G015082F00LogY ^ 2) = N3.frac (14664372224705317321) (19956750196247773202889) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (19956750196247773202889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (19956750196247773202889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 19956750196247773202889 - (14664372224705317321 : Int) * 1) * (19956750196247773202889 : Int) = (19942085824023067885568 : Int) * 1 * 19956750196247773202889 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G015082F00LogY ^ 2)) = N3.frac (19942085824023067885568) (19956750196247773202889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (8924498845259921477677651941678768671285209402514240675005666663978144061025234070152127845906538974647258732488778725284583816949396269764857613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (19956750196247773202889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8917941055454522671571830050560701204015765562907404479633137601253804412273969104407876690086087653175096052945973675944076208120110861732806656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19942085824023067885568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (38081372493891955697415952000780416001971629950808486718809845176838485622818518960089856044852479061412553790914881477299981 : Int) * 19956750196247773202889 * (8917941055454522671571830050560701204015765562907404479633137601253804412273969104407876690086087653175096052945973675944076208120110861732806656 : Int) = (38081372493891955697415952000780416001971629950808486718809845176838485622818518960089856044852479061412553790914881477299981 : Int) * 8924498845259921477677651941678768671285209402514240675005666663978144061025234070152127845906538974647258732488778725284583816949396269764857613 * (19942085824023067885568 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogP6) / ((1 : Rat) - (q11EdgeS000G015082F00LogY ^ 2))) = N3.frac (38081372493891955697415952000780416001971629950808486718809845176838485622818518960089856044852479061412553790914881477299981) (8917941055454522671571830050560701204015765562907404479633137601253804412273969104407876690086087653175096052945973675944076208120110861732806656) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (8917941055454522671571830050560701204015765562907404479633137601253804412273969104407876690086087653175096052945973675944076208120110861732806656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4458970527727261335785915025280350602007882781453702239816568800626902206136984552203938345043043826587548026472986837972038104060055430866403328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (38081372493891955697415952000780416001971629950808486718809845176838485622818518960089856044852479061412553790914881477299981 : Int) * (4458970527727261335785915025280350602007882781453702239816568800626902206136984552203938345043043826587548026472986837972038104060055430866403328 : Int) = (38081372493891955697415952000780416001971629950808486718809845176838485622818518960089856044852479061412553790914881477299981 : Int) * 1 * 8917941055454522671571830050560701204015765562907404479633137601253804412273969104407876690086087653175096052945973675944076208120110861732806656 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogP6) / ((1 : Rat) - (q11EdgeS000G015082F00LogY ^ 2)))) = N3.frac (38081372493891955697415952000780416001971629950808486718809845176838485622818518960089856044852479061412553790914881477299981) (4458970527727261335785915025280350602007882781453702239816568800626902206136984552203938345043043826587548026472986837972038104060055430866403328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G015082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G015082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G015082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G015082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1160782169553 : Int) * 68719476736 - (72548885597 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS000G015082F00LogUp - q11EdgeS000G015082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160782169552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (72548885597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1160782169552 : Int) = (1 : Int) * 1099511627776 * (72548885597 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G015082F00LogUp - q11EdgeS000G015082F00LogDown) / q11EdgeS000G015082F00LogDown) = N3.frac (1) (1160782169552) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2732839942277797417720853424404262732470894569138564728278151532181527699379302816086177087867434749484311392173787078578715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4458970527727261335785915025280350602007882781453702239816568800626902206136984552203938345043043826587548026472986837972038104060055430866403328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (245243379024999373468225326390419283110433552979953623189911284034479621337534150371216608977367410462315141456014276088462095723303048697652183040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((148196322828139271164125246400884423423783158829355535677721475794785405032386132025237339149080055368191499091618307603592 : Int) * 4458970527727261335785915025280350602007882781453702239816568800626902206136984552203938345043043826587548026472986837972038104060055430866403328 - (38081372493891955697415952000780416001971629950808486718809845176838485622818518960089856044852479061412553790914881477299981 : Int) * 2732839942277797417720853424404262732470894569138564728278151532181527699379302816086177087867434749484311392173787078578715) * (245243379024999373468225326390419283110433552979953623189911284034479621337534150371216608977367410462315141456014276088462095723303048697652183040 : Int) = (13299047048895220454089288316857186038028980508391719402866176031022409036636210226954750337330522051415111526462000588621096219363618199276422197 : Int) * 2732839942277797417720853424404262732470894569138564728278151532181527699379302816086177087867434749484311392173787078578715 * 4458970527727261335785915025280350602007882781453702239816568800626902206136984552203938345043043826587548026472986837972038104060055430866403328 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogP6) / ((1 : Rat) - (q11EdgeS000G015082F00LogY ^ 2))))) = N3.frac (13299047048895220454089288316857186038028980508391719402866176031022409036636210226954750337330522051415111526462000588621096219363618199276422197) (245243379024999373468225326390419283110433552979953623189911284034479621337534150371216608977367410462315141456014276088462095723303048697652183040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G015082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (245243379024999373468225326390419283110433552979953623189911284034479621337534150371216608977367410462315141456014276088462095723303048697652183040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (23388231184482514712164433135072639761966090486522066420546654132316553243401923215028439424263707205039514680482318505140504429178528661504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((13299047048895220454089288316857186038028980508391719402866176031022409036636210226954750337330522051415111526462000588621096219363618199276422197 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 245243379024999373468225326390419283110433552979953623189911284034479621337534150371216608977367410462315141456014276088462095723303048697652183040) * (23388231184482514712164433135072639761966090486522066420546654132316553243401923215028439424263707205039514680482318505140504429178528661504000000000000000000000 : Int) = (49902755471745706116653685375007916809612497488174742198048724248238890400292823283839097314744043710963087563067765600419426530993065035839163412366704286702629 : Int) * 245243379024999373468225326390419283110433552979953623189911284034479621337534150371216608977367410462315141456014276088462095723303048697652183040 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogP6) / ((1 : Rat) - (q11EdgeS000G015082F00LogY ^ 2))))) + ((q11EdgeS000G015082F00LogK : Rat) * L2.lo)) = N3.frac (49902755471745706116653685375007916809612497488174742198048724248238890400292823283839097314744043710963087563067765600419426530993065035839163412366704286702629) (23388231184482514712164433135072639761966090486522066420546654132316553243401923215028439424263707205039514680482318505140504429178528661504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2732839942277797417720853424404262732470894569138564728278151532181527699379302816086177087867434749484311392173787078578715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4458970527727261335785915025280350602007882781453702239816568800626902206136984552203938345043043826587548026472986837972038104060055430866403328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (245243379024999373468225326390419283110433552979953623189911284034479621337534150371216608977367410462315141456014276088462095723303048697652183040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((148196322828139271164125246400884423423783158829355535677721475794785405032386132025237339149080055368191499091618307603592 : Int) * 4458970527727261335785915025280350602007882781453702239816568800626902206136984552203938345043043826587548026472986837972038104060055430866403328 + (38081372493891955697415952000780416001971629950808486718809845176838485622818518960089856044852479061412553790914881477299981 : Int) * 2732839942277797417720853424404262732470894569138564728278151532181527699379302816086177087867434749484311392173787078578715) * (245243379024999373468225326390419283110433552979953623189911284034479621337534150371216608977367410462315141456014276088462095723303048697652183040 : Int) = (13299047048895220458278239291185301164744735228477565163083055325611342575705293196406983755840559137024995691395773285376477136364255161779420107 : Int) * 2732839942277797417720853424404262732470894569138564728278151532181527699379302816086177087867434749484311392173787078578715 * 4458970527727261335785915025280350602007882781453702239816568800626902206136984552203938345043043826587548026472986837972038104060055430866403328 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogP6) / ((1 : Rat) - (q11EdgeS000G015082F00LogY ^ 2))))) = N3.frac (13299047048895220458278239291185301164744735228477565163083055325611342575705293196406983755840559137024995691395773285376477136364255161779420107) (245243379024999373468225326390419283110433552979953623189911284034479621337534150371216608977367410462315141456014276088462095723303048697652183040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (245243379024999373468225326390419283110433552979953623189911284034479621337534150371216608977367410462315141456014276088462095723303048697652183040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160782169552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (245243379024999373468225326390419283110433552979953623189911284034479621337534150371216608977367410462315141456014276088462095723303048697652183040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((13299047048895220458278239291185301164744735228477565163083055325611342575705293196406983755840559137024995691395773285376477136364255161779420107 : Int) * 1160782169552 + (1 : Int) * 245243379024999373468225326390419283110433552979953623189911284034479621337534150371216608977367410462315141456014276088462095723303048697652183040) * (245243379024999373468225326390419283110433552979953623189911284034479621337534150371216608977367410462315141456014276088462095723303048697652183040 : Int) = (13299047049106494705469381308993738858415201729418738773116709960817350745702228350481723807539234136605988402779856550676876761681588497340103627 : Int) * 245243379024999373468225326390419283110433552979953623189911284034479621337534150371216608977367410462315141456014276088462095723303048697652183040 * 1160782169552 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogP6) / ((1 : Rat) - (q11EdgeS000G015082F00LogY ^ 2))))) + ((q11EdgeS000G015082F00LogUp - q11EdgeS000G015082F00LogDown) / q11EdgeS000G015082F00LogDown)) = N3.frac (13299047049106494705469381308993738858415201729418738773116709960817350745702228350481723807539234136605988402779856550676876761681588497340103627) (245243379024999373468225326390419283110433552979953623189911284034479621337534150371216608977367410462315141456014276088462095723303048697652183040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G015082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (245243379024999373468225326390419283110433552979953623189911284034479621337534150371216608977367410462315141456014276088462095723303048697652183040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (23388231184482514712164433135072639761966090486522066420546654132316553243401923215028439424263707205039514680482318505140504429178528661504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((13299047049106494705469381308993738858415201729418738773116709960817350745702228350481723807539234136605988402779856550676876761681588497340103627 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 245243379024999373468225326390419283110433552979953623189911284034479621337534150371216608977367410462315141456014276088462095723303048697652183040) * (23388231184482514712164433135072639761966090486522066420546654132316553243401923215028439424263707205039514680482318505140504429178528661504000000000000000000000 : Int) = (49902755471765854799449765309052902670512508283786913105983088051028082845917723336446672953917676765343936133247700883454964819747148013737672220232792118780891 : Int) * 245243379024999373468225326390419283110433552979953623189911284034479621337534150371216608977367410462315141456014276088462095723303048697652183040 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogP6) / ((1 : Rat) - (q11EdgeS000G015082F00LogY ^ 2))))) + ((q11EdgeS000G015082F00LogUp - q11EdgeS000G015082F00LogDown) / q11EdgeS000G015082F00LogDown)) + ((q11EdgeS000G015082F00LogK : Rat) * L2.hi)) = N3.frac (49902755471765854799449765309052902670512508283786913105983088051028082845917723336446672953917676765343936133247700883454964819747148013737672220232792118780891) (23388231184482514712164433135072639761966090486522066420546654132316553243401923215028439424263707205039514680482318505140504429178528661504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (23388231184482514712164433135072639761966090486522066420546654132316553243401923215028439424263707205039514680482318505140504429178528661504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2345994422000 : Int) * 23388231184482514712164433135072639761966090486522066420546654132316553243401923215028439424263707205039514680482318505140504429178528661504000000000000000000000 ≤ (49902755471745706116653685375007916809612497488174742198048724248238890400292823283839097314744043710963087563067765600419426530993065035839163412366704286702629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4379637389717667071934153835973762487688102789752183963420438047102189335614102317145545377608333120828532825379936305503569267440210973377758896844603448623104 rfl
  have hInt114 : (49902755471745706116653685375007916809612497488174742198048724248238890400292823283839097314744043710963087563067765600419426530993065035839163412366704286702629 : Int) * 1099511627776 < ((2345994422000 : Int)+1) * 23388231184482514712164433135072639761966090486522066420546654132316553243401923215028439424263707205039514680482318505140504429178528661504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19008593794764847640230279299098877274277987696769882457126216085214363907787820897882894046655374084210981855102382199636935161738317688126241103155396551376895 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogP6) / ((1 : Rat) - (q11EdgeS000G015082F00LogY ^ 2))))) + ((q11EdgeS000G015082F00LogK : Rat) * L2.lo))) = N3.frac (2345994422000) 1099511627776 := root129_rdn_cert (2345994422000 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (23388231184482514712164433135072639761966090486522066420546654132316553243401923215028439424263707205039514680482318505140504429178528661504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2345994422002 : Int)-1) * 23388231184482514712164433135072639761966090486522066420546654132316553243401923215028439424263707205039514680482318505140504429178528661504000000000000000000000 < (49902755471765854799449765309052902670512508283786913105983088051028082845917723336446672953917676765343936133247700883454964819747148013737672220232792118780891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3145117223895287713382844629976704985232885683254296114592218784341862452075703478962017075350165154491834409637600124738354833624533371789224174201404093628415 rfl
  have hInt118 : (49902755471765854799449765309052902670512508283786913105983088051028082845917723336446672953917676765343936133247700883454964819747148013737672220232792118780891 : Int) * 1099511627776 ≤ (2345994422002 : Int) * 23388231184482514712164433135072639761966090486522066420546654132316553243401923215028439424263707205039514680482318505140504429178528661504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20243113960587226998781588505095934776733204803267770305954435347974690791326219736066422348913542050547680270844718380402149595553995289714775825798595906371584 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogP6) / ((1 : Rat) - (q11EdgeS000G015082F00LogY ^ 2))))) + ((q11EdgeS000G015082F00LogUp - q11EdgeS000G015082F00LogDown) / q11EdgeS000G015082F00LogDown)) + ((q11EdgeS000G015082F00LogK : Rat) * L2.hi))) = N3.frac (2345994422002) 1099511627776 := root129_rup_cert (2345994422002 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G015082F00LogPositive.lo = N3.frac (146624651375) (68719476736) := rfl
  have hBridge121 : q11EdgeS000G015082F00LogPositive.hi = N3.frac (1172997211001) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2345994422000 : Int) * 68719476736 = (146624651375 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogP6) / ((1 : Rat) - (q11EdgeS000G015082F00LogY ^ 2))))) + ((q11EdgeS000G015082F00LogK : Rat) * L2.lo))) = q11EdgeS000G015082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2345994422002 : Int) * 549755813888 = (1172997211001 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G015082F00LogY * q11EdgeS000G015082F00LogP6) / ((1 : Rat) - (q11EdgeS000G015082F00LogY ^ 2))))) + ((q11EdgeS000G015082F00LogUp - q11EdgeS000G015082F00LogDown) / q11EdgeS000G015082F00LogDown)) + ((q11EdgeS000G015082F00LogK : Rat) * L2.hi))) = q11EdgeS000G015082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G015082F00LogValue : QI := ⟨((146624651375 : Rat) / 68719476736), ((1172997211001 : Rat) / 549755813888)⟩
theorem q11EdgeS000G015082F00LogValue_exact : logI q11EdgeS000G015082F00LogArgument = q11EdgeS000G015082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G015082F00LogArgument q11EdgeS000G015082F00LogK q11EdgeS000G015082F00LogPositive q11EdgeS000G015082F00LogValue q11EdgeS000G015082F00LogK_exact q11EdgeS000G015082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082F00LogArgument = N3.frac (211204739944506048125517213409327124842197241) (25007067809707036093241710360074456025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25007067809707036093241710360074456025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25007067809707036093241710360074456024999999 rfl
  have hInt7 : (0 : Int) * 25007067809707036093241710360074456025000000 < (211204739944506048125517213409327124842197241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211204739944506048125517213409327124842197240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G015082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G015082F00LogPositive.lo = N3.frac (146624651375) (68719476736) := rfl
  have hBridge10 : q11EdgeS000G015082F00LogPositive.hi = N3.frac (1172997211001) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G015082F00LogValue.lo = N3.frac (146624651375) (68719476736) := rfl
  have hBridge12 : q11EdgeS000G015082F00LogValue.hi = N3.frac (1172997211001) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (146624651375 : Int) * 68719476736 = (146624651375 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS000G015082F00LogPositive.lo = q11EdgeS000G015082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1172997211001 : Int) * 549755813888 = (1172997211001 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G015082F00LogPositive.hi = q11EdgeS000G015082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G015082F00AtanMagnitude : Rat := ((14532247214512135595829 : Rat) / 136128030950000000000)
def q11EdgeS000G015082F00AtanReduced : Rat := ((136128030950000000000 : Rat) / 14532247214512135595829)
def q11EdgeS000G015082F00AtanRatio : Rat := ((136128030950000000000 : Rat) / 14532247214512135595829)
def q11EdgeS000G015082F00AtanDown : Rat := ((10299463715 : Rat) / 1099511627776)
def q11EdgeS000G015082F00AtanUp : Rat := ((2574865929 : Rat) / 274877906944)
def q11EdgeS000G015082F00AtanIndex : Nat := 0
theorem q11EdgeS000G015082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G015082F00AtanArgument = q11EdgeS000G015082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G015082F00AtanArgument = N3.frac (14532247214512135595829) (136128030950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt5 : (0 : Int) * 136128030950000000000 ≤ (14532247214512135595829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14532247214512135595829 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G015082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G015082F00AtanMagnitude = N3.frac (14532247214512135595829) (136128030950000000000) := rfl
  have hInt8 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14532247214512135595829 : Int) * 136128030950000000000 = (14532247214512135595829 : Int) * 136128030950000000000 := rfl
  have hBridge11 : q11EdgeS000G015082F00AtanArgument = q11EdgeS000G015082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G015082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G015082F00AtanMagnitude = q11EdgeS000G015082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G015082F00AtanMagnitude = N3.frac (14532247214512135595829) (136128030950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt5 : (1 : Int) * 136128030950000000000 < (14532247214512135595829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14396119183562135595828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G015082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14532247214512135595829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14532247214512135595829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 136128030950000000000 * (14532247214512135595829 : Int) = (136128030950000000000 : Int) * 1 * (14532247214512135595829 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G015082F00AtanMagnitude) = N3.frac (136128030950000000000) (14532247214512135595829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G015082F00AtanReduced = N3.frac (136128030950000000000) (14532247214512135595829) := rfl
  have hInt14 : (14532247214512135595829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14532247214512135595829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (136128030950000000000 : Int) * 14532247214512135595829 = (136128030950000000000 : Int) * 14532247214512135595829 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G015082F00AtanMagnitude) = q11EdgeS000G015082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G015082F00AtanIndex_exact : atIdx q11EdgeS000G015082F00AtanReduced = q11EdgeS000G015082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G015082F00AtanReduced = N3.frac (136128030950000000000) (14532247214512135595829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14532247214512135595829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14532247214512135595828 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (136128030950000000000 : Int) * 8 < (1 : Int) * 14532247214512135595829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13443222966912135595828 rfl
  have hBridge13 : q11EdgeS000G015082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G015082F00AtanIndex]
theorem q11EdgeS000G015082F00AtanRatio_exact : (q11EdgeS000G015082F00AtanReduced - (q11EdgeS000G015082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G015082F00AtanReduced * ((q11EdgeS000G015082F00AtanIndex : Rat) / 4)) = q11EdgeS000G015082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G015082F00AtanReduced = N3.frac (136128030950000000000) (14532247214512135595829) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G015082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G015082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G015082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G015082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14532247214512135595829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14532247214512135595829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((136128030950000000000 : Int) * 1 - (0 : Int) * 14532247214512135595829) * (14532247214512135595829 : Int) = (136128030950000000000 : Int) * 14532247214512135595829 * 1 := rfl
  have hBridge16 : (q11EdgeS000G015082F00AtanReduced - ((q11EdgeS000G015082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (136128030950000000000) (14532247214512135595829) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14532247214512135595829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (136128030950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14532247214512135595829 * 1 := rfl
  have hBridge22 : (q11EdgeS000G015082F00AtanReduced * ((q11EdgeS000G015082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G015082F00AtanReduced * ((q11EdgeS000G015082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14532247214512135595829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14532247214512135595829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (136128030950000000000 : Int) * 1 * (14532247214512135595829 : Int) = (136128030950000000000 : Int) * 14532247214512135595829 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G015082F00AtanReduced - ((q11EdgeS000G015082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G015082F00AtanReduced * ((q11EdgeS000G015082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (136128030950000000000) (14532247214512135595829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G015082F00AtanRatio = N3.frac (136128030950000000000) (14532247214512135595829) := rfl
  have hInt35 : (14532247214512135595829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14532247214512135595829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (136128030950000000000 : Int) * 14532247214512135595829 = (136128030950000000000 : Int) * 14532247214512135595829 := rfl
  have hBridge38 : ((q11EdgeS000G015082F00AtanReduced - ((q11EdgeS000G015082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G015082F00AtanReduced * ((q11EdgeS000G015082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G015082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G015082F00AtanDown_exact : rdn q11EdgeS000G015082F00AtanRatio = q11EdgeS000G015082F00AtanDown := by
  have hBridge1 : q11EdgeS000G015082F00AtanRatio = N3.frac (136128030950000000000) (14532247214512135595829) := rfl
  have hInt2 : 0 < (14532247214512135595829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (10299463715 : Int) * 14532247214512135595829 ≤ (136128030950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12498645670799309155265 rfl
  have hInt4 : (136128030950000000000 : Int) * 1099511627776 < ((10299463715 : Int)+1) * 14532247214512135595829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2033601543712826440563 rfl
  have hBridge5 : (rdn q11EdgeS000G015082F00AtanRatio) = N3.frac (10299463715) 1099511627776 := root129_rdn_cert (10299463715 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G015082F00AtanDown = N3.frac (10299463715) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10299463715 : Int) * 1099511627776 = (10299463715 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G015082F00AtanRatio) = q11EdgeS000G015082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G015082F00AtanUp_exact : rup q11EdgeS000G015082F00AtanRatio = q11EdgeS000G015082F00AtanUp := by
  have hBridge1 : q11EdgeS000G015082F00AtanRatio = N3.frac (136128030950000000000) (14532247214512135595829) := rfl
  have hInt2 : 0 < (14532247214512135595829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((10299463716 : Int)-1) * 14532247214512135595829 < (136128030950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12498645670799309155264 rfl
  have hInt4 : (136128030950000000000 : Int) * 1099511627776 ≤ (10299463716 : Int) * 14532247214512135595829 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2033601543712826440564 rfl
  have hBridge5 : (rup q11EdgeS000G015082F00AtanRatio) = N3.frac (10299463716) 1099511627776 := root129_rup_cert (10299463716 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G015082F00AtanUp = N3.frac (2574865929) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10299463716 : Int) * 274877906944 = (2574865929 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G015082F00AtanRatio) = q11EdgeS000G015082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G015082F00AtanH0 : Rat := ((1789446827534775183723797749957103752522004330106815520283903878781660194832419913463209878190701945233286751904339720727593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS000G015082F00AtanH1 : Rat := ((493387029781065985751546601170988180061855399762191926187552172160270887684960734916202442778170271 : Rat) / (693 * 2 ^ 320))
def q11EdgeS000G015082F00AtanH2 : Rat := ((1224348279019683786209708385691570703400972471822540982114558157271506360893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G015082F00AtanH3 : Rat := ((144678788202638994715830354345829437309206133042799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G015082F00AtanH4 : Rat := ((13297229305185571507356911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G015082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G015082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G015082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G015082F00AtanP1 : Rat := ((106078952816601601225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G015082F00AtanP2 : Rat := ((11252744230666788785778007523233921500625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G015082F00AtanP3 : Rat := ((1193679324302188172538564014607964494499484032646329838265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G015082F00AtanP4 : Rat := ((126624252720804700224028967720773511820743127570082821884860117672204651875390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G015082F00AtanP5 : Rat := ((13432168129807678722167339186909654024871531282221995441892701706307393676730510487962683547353515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G015082F00AtanP6 : Rat := ((1424870329266528523124574605398119300069067009174183927804913547217931769090906697462664973092886783832468970508056640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G015082F00AtanH6_exact : hsum (-q11EdgeS000G015082F00AtanDown ^ 2) 6 0 = q11EdgeS000G015082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G015082F00AtanDown = N3.frac (10299463715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10299463715 : Int) * (10299463715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106078952816601601225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanDown) = N3.frac (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F00AtanDown ^ 2) = (q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanDown) := pow_two q11EdgeS000G015082F00AtanDown
  have hBridge8 : (q11EdgeS000G015082F00AtanDown ^ 2) = N3.frac (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082F00AtanDown ^ 2)) = N3.frac (-106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G015082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G015082F00AtanH5_exact : hsum (-q11EdgeS000G015082F00AtanDown ^ 2) 5 1 = q11EdgeS000G015082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G015082F00AtanDown = N3.frac (10299463715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10299463715 : Int) * (10299463715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106078952816601601225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanDown) = N3.frac (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F00AtanDown ^ 2) = (q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanDown) := pow_two q11EdgeS000G015082F00AtanDown
  have hBridge8 : (q11EdgeS000G015082F00AtanDown ^ 2) = N3.frac (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082F00AtanDown ^ 2)) = N3.frac (-106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-106078952816601601225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G015082F00AtanDown ^ 2)) * q11EdgeS000G015082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G015082F00AtanDown ^ 2)) * q11EdgeS000G015082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G015082F00AtanDown ^ 2)) * q11EdgeS000G015082F00AtanH6)) = q11EdgeS000G015082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082F00AtanDown ^ 2) 5 0 q11EdgeS000G015082F00AtanH6 q11EdgeS000G015082F00AtanH5 q11EdgeS000G015082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_124923f216e91f8c : q11EdgeS000G015082F00AtanH4 = N3.frac (13297229305185571507356911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G015082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F00AtanH4_exact : hsum (-q11EdgeS000G015082F00AtanDown ^ 2) 4 2 = q11EdgeS000G015082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G015082F00AtanDown = N3.frac (10299463715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10299463715 : Int) * (10299463715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106078952816601601225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanDown) = N3.frac (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F00AtanDown ^ 2) = (q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanDown) := pow_two q11EdgeS000G015082F00AtanDown
  have hBridge8 : (q11EdgeS000G015082F00AtanDown ^ 2) = N3.frac (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082F00AtanDown ^ 2)) = N3.frac (-106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082F00AtanH4 = N3.frac (13297229305185571507356911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_124923f216e91f8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-106078952816601601225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-106078952816601601225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G015082F00AtanDown ^ 2)) * q11EdgeS000G015082F00AtanH5) = N3.frac (-106078952816601601225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-106078952816601601225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297229305185571507356911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G015082F00AtanDown ^ 2)) * q11EdgeS000G015082F00AtanH5)) = N3.frac (13297229305185571507356911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297229305185571507356911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297229305185571507356911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G015082F00AtanDown ^ 2)) * q11EdgeS000G015082F00AtanH5)) = q11EdgeS000G015082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082F00AtanDown ^ 2) 4 1 q11EdgeS000G015082F00AtanH5 q11EdgeS000G015082F00AtanH4 q11EdgeS000G015082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d1f8236fafa25f68 : q11EdgeS000G015082F00AtanH3 = N3.frac (144678788202638994715830354345829437309206133042799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G015082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F00AtanH3_exact : hsum (-q11EdgeS000G015082F00AtanDown ^ 2) 3 3 = q11EdgeS000G015082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G015082F00AtanDown = N3.frac (10299463715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10299463715 : Int) * (10299463715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106078952816601601225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanDown) = N3.frac (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F00AtanDown ^ 2) = (q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanDown) := pow_two q11EdgeS000G015082F00AtanDown
  have hBridge8 : (q11EdgeS000G015082F00AtanDown ^ 2) = N3.frac (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082F00AtanDown ^ 2)) = N3.frac (-106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082F00AtanH3 = N3.frac (144678788202638994715830354345829437309206133042799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d1f8236fafa25f68
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082F00AtanH4 = N3.frac (13297229305185571507356911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_124923f216e91f8c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-106078952816601601225 : Int) * (13297229305185571507356911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1410556160056312333492013297511662390169815975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082F00AtanDown ^ 2)) * q11EdgeS000G015082F00AtanH4) = N3.frac (-1410556160056312333492013297511662390169815975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1410556160056312333492013297511662390169815975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144678788202638994715830354345829437309206133042799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G015082F00AtanDown ^ 2)) * q11EdgeS000G015082F00AtanH4)) = N3.frac (144678788202638994715830354345829437309206133042799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144678788202638994715830354345829437309206133042799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144678788202638994715830354345829437309206133042799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G015082F00AtanDown ^ 2)) * q11EdgeS000G015082F00AtanH4)) = q11EdgeS000G015082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082F00AtanDown ^ 2) 3 2 q11EdgeS000G015082F00AtanH4 q11EdgeS000G015082F00AtanH3 q11EdgeS000G015082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_aa7fa5c8fe6fd9b3 : q11EdgeS000G015082F00AtanH2 = N3.frac (1224348279019683786209708385691570703400972471822540982114558157271506360893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G015082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F00AtanH2_exact : hsum (-q11EdgeS000G015082F00AtanDown ^ 2) 2 4 = q11EdgeS000G015082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G015082F00AtanDown = N3.frac (10299463715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10299463715 : Int) * (10299463715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106078952816601601225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanDown) = N3.frac (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F00AtanDown ^ 2) = (q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanDown) := pow_two q11EdgeS000G015082F00AtanDown
  have hBridge8 : (q11EdgeS000G015082F00AtanDown ^ 2) = N3.frac (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082F00AtanDown ^ 2)) = N3.frac (-106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082F00AtanH2 = N3.frac (1224348279019683786209708385691570703400972471822540982114558157271506360893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_aa7fa5c8fe6fd9b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082F00AtanH3 = N3.frac (144678788202638994715830354345829437309206133042799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d1f8236fafa25f68
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-106078952816601601225 : Int) * (144678788202638994715830354345829437309206133042799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-15347374347310838303356464654365613494773742452591172742988044855828775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082F00AtanDown ^ 2)) * q11EdgeS000G015082F00AtanH3) = N3.frac (-15347374347310838303356464654365613494773742452591172742988044855828775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-15347374347310838303356464654365613494773742452591172742988044855828775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224348279019683786209708385691570703400972471822540982114558157271506360893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G015082F00AtanDown ^ 2)) * q11EdgeS000G015082F00AtanH3)) = N3.frac (1224348279019683786209708385691570703400972471822540982114558157271506360893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224348279019683786209708385691570703400972471822540982114558157271506360893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224348279019683786209708385691570703400972471822540982114558157271506360893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G015082F00AtanDown ^ 2)) * q11EdgeS000G015082F00AtanH3)) = q11EdgeS000G015082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082F00AtanDown ^ 2) 2 3 q11EdgeS000G015082F00AtanH3 q11EdgeS000G015082F00AtanH2 q11EdgeS000G015082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_33799e865914f077 : q11EdgeS000G015082F00AtanH1 = N3.frac (493387029781065985751546601170988180061855399762191926187552172160270887684960734916202442778170271) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G015082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F00AtanH1_exact : hsum (-q11EdgeS000G015082F00AtanDown ^ 2) 1 5 = q11EdgeS000G015082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G015082F00AtanDown = N3.frac (10299463715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10299463715 : Int) * (10299463715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106078952816601601225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanDown) = N3.frac (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F00AtanDown ^ 2) = (q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanDown) := pow_two q11EdgeS000G015082F00AtanDown
  have hBridge8 : (q11EdgeS000G015082F00AtanDown ^ 2) = N3.frac (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082F00AtanDown ^ 2)) = N3.frac (-106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082F00AtanH1 = N3.frac (493387029781065985751546601170988180061855399762191926187552172160270887684960734916202442778170271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_33799e865914f077
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082F00AtanH2 = N3.frac (1224348279019683786209708385691570703400972471822540982114558157271506360893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_aa7fa5c8fe6fd9b3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-106078952816601601225 : Int) * (1224348279019683786209708385691570703400972471822540982114558157271506360893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-25975516664243281703412954178358411369344902194863670214439246661868970367232139101799304178785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082F00AtanDown ^ 2)) * q11EdgeS000G015082F00AtanH2) = N3.frac (-25975516664243281703412954178358411369344902194863670214439246661868970367232139101799304178785) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-25975516664243281703412954178358411369344902194863670214439246661868970367232139101799304178785 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493387029781065985751546601170988180061855399762191926187552172160270887684960734916202442778170271 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G015082F00AtanDown ^ 2)) * q11EdgeS000G015082F00AtanH2)) = N3.frac (493387029781065985751546601170988180061855399762191926187552172160270887684960734916202442778170271) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493387029781065985751546601170988180061855399762191926187552172160270887684960734916202442778170271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493387029781065985751546601170988180061855399762191926187552172160270887684960734916202442778170271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G015082F00AtanDown ^ 2)) * q11EdgeS000G015082F00AtanH2)) = q11EdgeS000G015082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082F00AtanDown ^ 2) 1 4 q11EdgeS000G015082F00AtanH2 q11EdgeS000G015082F00AtanH1 q11EdgeS000G015082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_27341676d7da5042 : q11EdgeS000G015082F00AtanH0 = N3.frac (1789446827534775183723797749957103752522004330106815520283903878781660194832419913463209878190701945233286751904339720727593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G015082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F00AtanH0_exact : hsum (-q11EdgeS000G015082F00AtanDown ^ 2) 0 6 = q11EdgeS000G015082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G015082F00AtanDown = N3.frac (10299463715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10299463715 : Int) * (10299463715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106078952816601601225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanDown) = N3.frac (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F00AtanDown ^ 2) = (q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanDown) := pow_two q11EdgeS000G015082F00AtanDown
  have hBridge8 : (q11EdgeS000G015082F00AtanDown ^ 2) = N3.frac (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082F00AtanDown ^ 2)) = N3.frac (-106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082F00AtanH0 = N3.frac (1789446827534775183723797749957103752522004330106815520283903878781660194832419913463209878190701945233286751904339720727593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_27341676d7da5042
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082F00AtanH1 = N3.frac (493387029781065985751546601170988180061855399762191926187552172160270887684960734916202442778170271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_33799e865914f077
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-106078952816601601225 : Int) * (493387029781065985751546601170988180061855399762191926187552172160270887684960734916202442778170271 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-52337979452468907754236240983476388481784323836374107743055301008607225251034415134351632433571951794146272774292181975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082F00AtanDown ^ 2)) * q11EdgeS000G015082F00AtanH1) = N3.frac (-52337979452468907754236240983476388481784323836374107743055301008607225251034415134351632433571951794146272774292181975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-52337979452468907754236240983476388481784323836374107743055301008607225251034415134351632433571951794146272774292181975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789446827534775183723797749957103752522004330106815520283903878781660194832419913463209878190701945233286751904339720727593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G015082F00AtanDown ^ 2)) * q11EdgeS000G015082F00AtanH1)) = N3.frac (1789446827534775183723797749957103752522004330106815520283903878781660194832419913463209878190701945233286751904339720727593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789446827534775183723797749957103752522004330106815520283903878781660194832419913463209878190701945233286751904339720727593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789446827534775183723797749957103752522004330106815520283903878781660194832419913463209878190701945233286751904339720727593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G015082F00AtanDown ^ 2)) * q11EdgeS000G015082F00AtanH1)) = q11EdgeS000G015082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082F00AtanDown ^ 2) 0 5 q11EdgeS000G015082F00AtanH1 q11EdgeS000G015082F00AtanH0 q11EdgeS000G015082F00AtanH1_exact hBridge33
theorem q11EdgeS000G015082F00AtanP0_exact : (q11EdgeS000G015082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G015082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G015082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G015082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d69db423ee74d8d7 : q11EdgeS000G015082F00AtanP1 = N3.frac (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G015082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F00AtanP1_exact : (q11EdgeS000G015082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G015082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G015082F00AtanP1 = N3.frac (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d69db423ee74d8d7
  have hBridge2 : q11EdgeS000G015082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G015082F00AtanDown = N3.frac (10299463715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10299463715 : Int) * (10299463715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106078952816601601225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanDown) = N3.frac (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F00AtanDown ^ 2) = (q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanDown) := pow_two q11EdgeS000G015082F00AtanDown
  have hBridge10 : (q11EdgeS000G015082F00AtanDown ^ 2) = N3.frac (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (106078952816601601225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106078952816601601225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F00AtanP0 * (q11EdgeS000G015082F00AtanDown ^ 2)) = N3.frac (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106078952816601601225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (106078952816601601225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082F00AtanP0 * (q11EdgeS000G015082F00AtanDown ^ 2)) = q11EdgeS000G015082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F00AtanDown ^ 2) 0 q11EdgeS000G015082F00AtanP0 q11EdgeS000G015082F00AtanP1 q11EdgeS000G015082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_18d97d829aa7c4c8 : q11EdgeS000G015082F00AtanP2 = N3.frac (11252744230666788785778007523233921500625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G015082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F00AtanP2_exact : (q11EdgeS000G015082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G015082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G015082F00AtanP2 = N3.frac (11252744230666788785778007523233921500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_18d97d829aa7c4c8
  have hBridge2 : q11EdgeS000G015082F00AtanP1 = N3.frac (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d69db423ee74d8d7
  have hBridge3 : q11EdgeS000G015082F00AtanDown = N3.frac (10299463715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10299463715 : Int) * (10299463715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106078952816601601225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanDown) = N3.frac (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F00AtanDown ^ 2) = (q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanDown) := pow_two q11EdgeS000G015082F00AtanDown
  have hBridge10 : (q11EdgeS000G015082F00AtanDown ^ 2) = N3.frac (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106078952816601601225 : Int) * (106078952816601601225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (11252744230666788785778007523233921500625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F00AtanP1 * (q11EdgeS000G015082F00AtanDown ^ 2)) = N3.frac (11252744230666788785778007523233921500625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11252744230666788785778007523233921500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (11252744230666788785778007523233921500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082F00AtanP1 * (q11EdgeS000G015082F00AtanDown ^ 2)) = q11EdgeS000G015082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F00AtanDown ^ 2) 1 q11EdgeS000G015082F00AtanP1 q11EdgeS000G015082F00AtanP2 q11EdgeS000G015082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_accb3dbfeba70093 : q11EdgeS000G015082F00AtanP3 = N3.frac (1193679324302188172538564014607964494499484032646329838265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G015082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F00AtanP3_exact : (q11EdgeS000G015082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G015082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G015082F00AtanP3 = N3.frac (1193679324302188172538564014607964494499484032646329838265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_accb3dbfeba70093
  have hBridge2 : q11EdgeS000G015082F00AtanP2 = N3.frac (11252744230666788785778007523233921500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_18d97d829aa7c4c8
  have hBridge3 : q11EdgeS000G015082F00AtanDown = N3.frac (10299463715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10299463715 : Int) * (10299463715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106078952816601601225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanDown) = N3.frac (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F00AtanDown ^ 2) = (q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanDown) := pow_two q11EdgeS000G015082F00AtanDown
  have hBridge10 : (q11EdgeS000G015082F00AtanDown ^ 2) = N3.frac (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11252744230666788785778007523233921500625 : Int) * (106078952816601601225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1193679324302188172538564014607964494499484032646329838265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F00AtanP2 * (q11EdgeS000G015082F00AtanDown ^ 2)) = N3.frac (1193679324302188172538564014607964494499484032646329838265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1193679324302188172538564014607964494499484032646329838265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1193679324302188172538564014607964494499484032646329838265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082F00AtanP2 * (q11EdgeS000G015082F00AtanDown ^ 2)) = q11EdgeS000G015082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F00AtanDown ^ 2) 2 q11EdgeS000G015082F00AtanP2 q11EdgeS000G015082F00AtanP3 q11EdgeS000G015082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f62d563f3694cb7a : q11EdgeS000G015082F00AtanP4 = N3.frac (126624252720804700224028967720773511820743127570082821884860117672204651875390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G015082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F00AtanP4_exact : (q11EdgeS000G015082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G015082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G015082F00AtanP4 = N3.frac (126624252720804700224028967720773511820743127570082821884860117672204651875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f62d563f3694cb7a
  have hBridge2 : q11EdgeS000G015082F00AtanP3 = N3.frac (1193679324302188172538564014607964494499484032646329838265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_accb3dbfeba70093
  have hBridge3 : q11EdgeS000G015082F00AtanDown = N3.frac (10299463715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10299463715 : Int) * (10299463715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106078952816601601225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanDown) = N3.frac (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F00AtanDown ^ 2) = (q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanDown) := pow_two q11EdgeS000G015082F00AtanDown
  have hBridge10 : (q11EdgeS000G015082F00AtanDown ^ 2) = N3.frac (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1193679324302188172538564014607964494499484032646329838265625 : Int) * (106078952816601601225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (126624252720804700224028967720773511820743127570082821884860117672204651875390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F00AtanP3 * (q11EdgeS000G015082F00AtanDown ^ 2)) = N3.frac (126624252720804700224028967720773511820743127570082821884860117672204651875390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (126624252720804700224028967720773511820743127570082821884860117672204651875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (126624252720804700224028967720773511820743127570082821884860117672204651875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082F00AtanP3 * (q11EdgeS000G015082F00AtanDown ^ 2)) = q11EdgeS000G015082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F00AtanDown ^ 2) 3 q11EdgeS000G015082F00AtanP3 q11EdgeS000G015082F00AtanP4 q11EdgeS000G015082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a44bcf0473204722 : q11EdgeS000G015082F00AtanP5 = N3.frac (13432168129807678722167339186909654024871531282221995441892701706307393676730510487962683547353515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G015082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F00AtanP5_exact : (q11EdgeS000G015082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G015082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G015082F00AtanP5 = N3.frac (13432168129807678722167339186909654024871531282221995441892701706307393676730510487962683547353515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a44bcf0473204722
  have hBridge2 : q11EdgeS000G015082F00AtanP4 = N3.frac (126624252720804700224028967720773511820743127570082821884860117672204651875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f62d563f3694cb7a
  have hBridge3 : q11EdgeS000G015082F00AtanDown = N3.frac (10299463715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10299463715 : Int) * (10299463715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106078952816601601225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanDown) = N3.frac (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F00AtanDown ^ 2) = (q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanDown) := pow_two q11EdgeS000G015082F00AtanDown
  have hBridge10 : (q11EdgeS000G015082F00AtanDown ^ 2) = N3.frac (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (126624252720804700224028967720773511820743127570082821884860117672204651875390625 : Int) * (106078952816601601225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (13432168129807678722167339186909654024871531282221995441892701706307393676730510487962683547353515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F00AtanP4 * (q11EdgeS000G015082F00AtanDown ^ 2)) = N3.frac (13432168129807678722167339186909654024871531282221995441892701706307393676730510487962683547353515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13432168129807678722167339186909654024871531282221995441892701706307393676730510487962683547353515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (13432168129807678722167339186909654024871531282221995441892701706307393676730510487962683547353515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082F00AtanP4 * (q11EdgeS000G015082F00AtanDown ^ 2)) = q11EdgeS000G015082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F00AtanDown ^ 2) 4 q11EdgeS000G015082F00AtanP4 q11EdgeS000G015082F00AtanP5 q11EdgeS000G015082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2464f523d1301555 : q11EdgeS000G015082F00AtanP6 = N3.frac (1424870329266528523124574605398119300069067009174183927804913547217931769090906697462664973092886783832468970508056640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G015082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F00AtanP6_exact : (q11EdgeS000G015082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G015082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G015082F00AtanP6 = N3.frac (1424870329266528523124574605398119300069067009174183927804913547217931769090906697462664973092886783832468970508056640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2464f523d1301555
  have hBridge2 : q11EdgeS000G015082F00AtanP5 = N3.frac (13432168129807678722167339186909654024871531282221995441892701706307393676730510487962683547353515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a44bcf0473204722
  have hBridge3 : q11EdgeS000G015082F00AtanDown = N3.frac (10299463715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10299463715 : Int) * (10299463715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106078952816601601225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanDown) = N3.frac (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F00AtanDown ^ 2) = (q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanDown) := pow_two q11EdgeS000G015082F00AtanDown
  have hBridge10 : (q11EdgeS000G015082F00AtanDown ^ 2) = N3.frac (106078952816601601225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13432168129807678722167339186909654024871531282221995441892701706307393676730510487962683547353515625 : Int) * (106078952816601601225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1424870329266528523124574605398119300069067009174183927804913547217931769090906697462664973092886783832468970508056640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F00AtanP5 * (q11EdgeS000G015082F00AtanDown ^ 2)) = N3.frac (1424870329266528523124574605398119300069067009174183927804913547217931769090906697462664973092886783832468970508056640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1424870329266528523124574605398119300069067009174183927804913547217931769090906697462664973092886783832468970508056640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1424870329266528523124574605398119300069067009174183927804913547217931769090906697462664973092886783832468970508056640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082F00AtanP5 * (q11EdgeS000G015082F00AtanDown ^ 2)) = q11EdgeS000G015082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F00AtanDown ^ 2) 5 q11EdgeS000G015082F00AtanP5 q11EdgeS000G015082F00AtanP6 q11EdgeS000G015082F00AtanP5_exact hBridge19
def q11EdgeS000G015082F00AtanSeries : QI := ⟨((289651922537234358592527273219460821616564300961015071373834652686560675658544359472185767258986973418883903346686685627946152444795400776690867125060468683185 : Rat) / (9009 * 2 ^ 520)), ((289651922565358191282324067572082384296719276086159270369308162163988800389617491586973971830926861094590067331405400644710218704650533236617971888212473597519 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G015082F00AtanShifted : QI := ⟨((289651922537234358592527273219460821616564300961015071373834652686560675658544359472185767258986973418883903346686685627946152444795400776690867125060468683185 : Rat) / (9009 * 2 ^ 520)), ((289651922565358191282324067572082384296719276086159270369308162163988800389617491586973971830926861094590067331405400644710218704650533236617971888212473597519 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G015082F00AtanPositive : QI := ⟨((4604651235767271982803759292249020931286788426257782781062905342081274376844705386026808663234690408501662942091335698318852501006618266116197635433605557798660153044329593057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4604651235769954080510020850748635000270422882498670888146361797886567051940660274883152371360759820362094280734554342006219007815201502818646307226386970211742533201055155999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G015082F00AtanValue : QI := ⟨((858404831847 : Rat) / 549755813888), ((107300603981 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_6ee3e479311bf597 : q11EdgeS000G015082F00AtanSeries.lo = N3.frac (289651922537234358592527273219460821616564300961015071373834652686560675658544359472185767258986973418883903346686685627946152444795400776690867125060468683185) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_81569ade3de96175 : q11EdgeS000G015082F00AtanSeries.hi = N3.frac (289651922565358191282324067572082384296719276086159270369308162163988800389617491586973971830926861094590067331405400644710218704650533236617971888212473597519) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F00AtanSeries_exact : atser q11EdgeS000G015082F00AtanRatio = q11EdgeS000G015082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G015082F00AtanRatio q11EdgeS000G015082F00AtanDown q11EdgeS000G015082F00AtanUp q11EdgeS000G015082F00AtanH0 q11EdgeS000G015082F00AtanP6 q11EdgeS000G015082F00AtanSeries
    q11EdgeS000G015082F00AtanDown_exact q11EdgeS000G015082F00AtanUp_exact q11EdgeS000G015082F00AtanH0_exact q11EdgeS000G015082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082F00AtanDown = N3.frac (10299463715) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G015082F00AtanUp = N3.frac (2574865929) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G015082F00AtanH0 = N3.frac (1789446827534775183723797749957103752522004330106815520283903878781660194832419913463209878190701945233286751904339720727593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_27341676d7da5042
  have hBridge7 : q11EdgeS000G015082F00AtanP6 = N3.frac (1424870329266528523124574605398119300069067009174183927804913547217931769090906697462664973092886783832468970508056640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2464f523d1301555
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (10299463715 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10299463715 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G015082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (10299463715 : Int) * (1789446827534775183723797749957103752522004330106815520283903878781660194832419913463209878190701945233286751904339720727593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (18430342670116279905445713507681832905590723337008028525362914498059467584136339404357770127854704535310154111428954104667077502787995 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanH0) = N3.frac (18430342670116279905445713507681832905590723337008028525362914498059467584136339404357770127854704535310154111428954104667077502787995) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10299463715 : Int) * (1424870329266528523124574605398119300069067009174183927804913547217931769090906697462664973092886783832468970508056640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (14675400254860713087934094573108372860302552654893079479162886678283027453097552066967200457571638754685562800611134485281982421875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanP6) = N3.frac (14675400254860713087934094573108372860302552654893079479162886678283027453097552066967200457571638754685562800611134485281982421875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (14675400254860713087934094573108372860302552654893079479162886678283027453097552066967200457571638754685562800611134485281982421875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (14675400254860713087934094573108372860302552654893079479162886678283027453097552066967200457571638754685562800611134485281982421875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanP6) / (13 : Rat)) = N3.frac (14675400254860713087934094573108372860302552654893079479162886678283027453097552066967200457571638754685562800611134485281982421875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((18430342670116279905445713507681832905590723337008028525362914498059467584136339404357770127854704535310154111428954104667077502787995 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (14675400254860713087934094573108372860302552654893079479162886678283027453097552066967200457571638754685562800611134485281982421875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (289651922537234358592527273219460821616564300961015071373834652686560675658544359472185767258986973418883903346686685627946152444795400776690867125060468683185 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanH0) - ((q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanP6) / (13 : Rat))) = N3.frac (289651922537234358592527273219460821616564300961015071373834652686560675658544359472185767258986973418883903346686685627946152444795400776690867125060468683185) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((18430342670116279905445713507681832905590723337008028525362914498059467584136339404357770127854704535310154111428954104667077502787995 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (14675400254860713087934094573108372860302552654893079479162886678283027453097552066967200457571638754685562800611134485281982421875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (289651922537234358592527293559565574853512640837670149702039437065898655340352517591946703359263023412091068163226519822237466438985442423723263725888105401935 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanH0) + ((q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanP6) / (13 : Rat))) = N3.frac (289651922537234358592527293559565574853512640837670149702039437065898655340352517591946703359263023412091068163226519822237466438985442423723263725888105401935) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2574865929 : Int) * 1099511627776 - (10299463715 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G015082F00AtanUp - q11EdgeS000G015082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((289651922537234358592527293559565574853512640837670149702039437065898655340352517591946703359263023412091068163226519822237466438985442423723263725888105401935 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (289651922565358191282324067572082384296719276086159270369308162163988800389617491586973971830926861094590067331405400644710218704650533236617971888212473597519 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanH0) + ((q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G015082F00AtanUp - q11EdgeS000G015082F00AtanDown)) = N3.frac (289651922565358191282324067572082384296719276086159270369308162163988800389617491586973971830926861094590067331405400644710218704650533236617971888212473597519) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G015082F00AtanSeries.lo = N3.frac (289651922537234358592527273219460821616564300961015071373834652686560675658544359472185767258986973418883903346686685627946152444795400776690867125060468683185) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ee3e479311bf597
  have hBridge52 : q11EdgeS000G015082F00AtanSeries.hi = N3.frac (289651922565358191282324067572082384296719276086159270369308162163988800389617491586973971830926861094590067331405400644710218704650533236617971888212473597519) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81569ade3de96175
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (289651922537234358592527273219460821616564300961015071373834652686560675658544359472185767258986973418883903346686685627946152444795400776690867125060468683185 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (289651922537234358592527273219460821616564300961015071373834652686560675658544359472185767258986973418883903346686685627946152444795400776690867125060468683185 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanH0) - ((q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanP6) / (13 : Rat))) = q11EdgeS000G015082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (289651922565358191282324067572082384296719276086159270369308162163988800389617491586973971830926861094590067331405400644710218704650533236617971888212473597519 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (289651922565358191282324067572082384296719276086159270369308162163988800389617491586973971830926861094590067331405400644710218704650533236617971888212473597519 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanH0) + ((q11EdgeS000G015082F00AtanDown * q11EdgeS000G015082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G015082F00AtanUp - q11EdgeS000G015082F00AtanDown)) = q11EdgeS000G015082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0d3f6ca19905f7c7 : q11EdgeS000G015082F00AtanShifted.lo = N3.frac (289651922537234358592527273219460821616564300961015071373834652686560675658544359472185767258986973418883903346686685627946152444795400776690867125060468683185) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_077ac82e1139fef9 : q11EdgeS000G015082F00AtanShifted.hi = N3.frac (289651922565358191282324067572082384296719276086159270369308162163988800389617491586973971830926861094590067331405400644710218704650533236617971888212473597519) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F00AtanShifted_exact : atanS q11EdgeS000G015082F00AtanReduced = q11EdgeS000G015082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G015082F00AtanReduced q11EdgeS000G015082F00AtanRatio q11EdgeS000G015082F00AtanIndex q11EdgeS000G015082F00AtanSeries q11EdgeS000G015082F00AtanShifted
    q11EdgeS000G015082F00AtanIndex_exact q11EdgeS000G015082F00AtanRatio_exact q11EdgeS000G015082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082F00AtanSeries.lo = N3.frac (289651922537234358592527273219460821616564300961015071373834652686560675658544359472185767258986973418883903346686685627946152444795400776690867125060468683185) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ee3e479311bf597
  have hBridge5 : q11EdgeS000G015082F00AtanSeries.hi = N3.frac (289651922565358191282324067572082384296719276086159270369308162163988800389617491586973971830926861094590067331405400644710218704650533236617971888212473597519) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81569ade3de96175
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (289651922537234358592527273219460821616564300961015071373834652686560675658544359472185767258986973418883903346686685627946152444795400776690867125060468683185 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (289651922537234358592527273219460821616564300961015071373834652686560675658544359472185767258986973418883903346686685627946152444795400776690867125060468683185 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G015082F00AtanSeries.lo) = N3.frac (289651922537234358592527273219460821616564300961015071373834652686560675658544359472185767258986973418883903346686685627946152444795400776690867125060468683185) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (289651922565358191282324067572082384296719276086159270369308162163988800389617491586973971830926861094590067331405400644710218704650533236617971888212473597519 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (289651922565358191282324067572082384296719276086159270369308162163988800389617491586973971830926861094590067331405400644710218704650533236617971888212473597519 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G015082F00AtanSeries.hi) = N3.frac (289651922565358191282324067572082384296719276086159270369308162163988800389617491586973971830926861094590067331405400644710218704650533236617971888212473597519) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G015082F00AtanShifted.lo = N3.frac (289651922537234358592527273219460821616564300961015071373834652686560675658544359472185767258986973418883903346686685627946152444795400776690867125060468683185) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d3f6ca19905f7c7
  have hBridge17 : q11EdgeS000G015082F00AtanShifted.hi = N3.frac (289651922565358191282324067572082384296719276086159270369308162163988800389617491586973971830926861094590067331405400644710218704650533236617971888212473597519) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_077ac82e1139fef9
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (289651922537234358592527273219460821616564300961015071373834652686560675658544359472185767258986973418883903346686685627946152444795400776690867125060468683185 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (289651922537234358592527273219460821616564300961015071373834652686560675658544359472185767258986973418883903346686685627946152444795400776690867125060468683185 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G015082F00AtanSeries.lo) = q11EdgeS000G015082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (289651922565358191282324067572082384296719276086159270369308162163988800389617491586973971830926861094590067331405400644710218704650533236617971888212473597519 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (289651922565358191282324067572082384296719276086159270369308162163988800389617491586973971830926861094590067331405400644710218704650533236617971888212473597519 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G015082F00AtanSeries.hi) = q11EdgeS000G015082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G015082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5bc4cd745d82c65d : q11EdgeS000G015082F00AtanPositive.lo = N3.frac (4604651235767271982803759292249020931286788426257782781062905342081274376844705386026808663234690408501662942091335698318852501006618266116197635433605557798660153044329593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ab2a11f3d21edd19 : q11EdgeS000G015082F00AtanPositive.hi = N3.frac (4604651235769954080510020850748635000270422882498670888146361797886567051940660274883152371360759820362094280734554342006219007815201502818646307226386970211742533201055155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F00AtanPositive_exact : atanP q11EdgeS000G015082F00AtanMagnitude = q11EdgeS000G015082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G015082F00AtanMagnitude q11EdgeS000G015082F00AtanReduced q11EdgeS000G015082F00AtanShifted q11EdgeS000G015082F00AtanPositive
    q11EdgeS000G015082F00AtanReduced_exact q11EdgeS000G015082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082F00AtanMagnitude = N3.frac (14532247214512135595829) (136128030950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt7 : (1 : Int) * 136128030950000000000 < (14532247214512135595829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14396119183562135595828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G015082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G015082F00AtanShifted.lo = N3.frac (289651922537234358592527273219460821616564300961015071373834652686560675658544359472185767258986973418883903346686685627946152444795400776690867125060468683185) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d3f6ca19905f7c7
  have hBridge24 : q11EdgeS000G015082F00AtanShifted.hi = N3.frac (289651922565358191282324067572082384296719276086159270369308162163988800389617491586973971830926861094590067331405400644710218704650533236617971888212473597519) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_077ac82e1139fef9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (289651922565358191282324067572082384296719276086159270369308162163988800389617491586973971830926861094590067331405400644710218704650533236617971888212473597519 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4604651235767271982803759292249020931286788426257782781062905342081274376844705386026808663234690408501662942091335698318852501006618266116197635433605557798660153044329593057 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G015082F00AtanShifted.hi) = N3.frac (4604651235767271982803759292249020931286788426257782781062905342081274376844705386026808663234690408501662942091335698318852501006618266116197635433605557798660153044329593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (289651922537234358592527273219460821616564300961015071373834652686560675658544359472185767258986973418883903346686685627946152444795400776690867125060468683185 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4604651235769954080510020850748635000270422882498670888146361797886567051940660274883152371360759820362094280734554342006219007815201502818646307226386970211742533201055155999 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G015082F00AtanShifted.lo) = N3.frac (4604651235769954080510020850748635000270422882498670888146361797886567051940660274883152371360759820362094280734554342006219007815201502818646307226386970211742533201055155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G015082F00AtanPositive.lo = N3.frac (4604651235767271982803759292249020931286788426257782781062905342081274376844705386026808663234690408501662942091335698318852501006618266116197635433605557798660153044329593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5bc4cd745d82c65d
  have hBridge46 : q11EdgeS000G015082F00AtanPositive.hi = N3.frac (4604651235769954080510020850748635000270422882498670888146361797886567051940660274883152371360759820362094280734554342006219007815201502818646307226386970211742533201055155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab2a11f3d21edd19
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4604651235767271982803759292249020931286788426257782781062905342081274376844705386026808663234690408501662942091335698318852501006618266116197635433605557798660153044329593057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4604651235767271982803759292249020931286788426257782781062905342081274376844705386026808663234690408501662942091335698318852501006618266116197635433605557798660153044329593057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G015082F00AtanShifted.hi) = q11EdgeS000G015082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4604651235769954080510020850748635000270422882498670888146361797886567051940660274883152371360759820362094280734554342006219007815201502818646307226386970211742533201055155999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4604651235769954080510020850748635000270422882498670888146361797886567051940660274883152371360759820362094280734554342006219007815201502818646307226386970211742533201055155999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G015082F00AtanShifted.lo) = q11EdgeS000G015082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G015082F00AtanValue_exact : atanI q11EdgeS000G015082F00AtanArgument = q11EdgeS000G015082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G015082F00AtanArgument q11EdgeS000G015082F00AtanMagnitude q11EdgeS000G015082F00AtanPositive q11EdgeS000G015082F00AtanValue
    q11EdgeS000G015082F00AtanMagnitude_exact q11EdgeS000G015082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082F00AtanArgument = N3.frac (14532247214512135595829) (136128030950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt7 : (0 : Int) * 136128030950000000000 ≤ (14532247214512135595829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14532247214512135595829 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G015082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G015082F00AtanPositive.lo = N3.frac (4604651235767271982803759292249020931286788426257782781062905342081274376844705386026808663234690408501662942091335698318852501006618266116197635433605557798660153044329593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5bc4cd745d82c65d
  have hBridge10 : q11EdgeS000G015082F00AtanPositive.hi = N3.frac (4604651235769954080510020850748635000270422882498670888146361797886567051940660274883152371360759820362094280734554342006219007815201502818646307226386970211742533201055155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab2a11f3d21edd19
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1716809663694 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4604651235767271982803759292249020931286788426257782781062905342081274376844705386026808663234690408501662942091335698318852501006618266116197635433605557798660153044329593057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 283833665505928893392682121095674239427916876416678474061137150918528638682573652599891447002125345844602057138341070338738232303833005182120919363243096000112748749737951232 rfl
  have hInt13 : (4604651235767271982803759292249020931286788426257782781062905342081274376844705386026808663234690408501662942091335698318852501006618266116197635433605557798660153044329593057 : Int) * 1099511627776 < ((1716809663694 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2665163933147705317302200476776309836804055942863518594784360042599278298498397653894446579174281709332631756592177797633465594118355145419622751142025742399887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G015082F00AtanPositive.lo) = N3.frac (1716809663694) 1099511627776 := root129_rdn_cert (1716809663694 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1716809663696 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4604651235769954080510020850748635000270422882498670888146361797886567051940660274883152371360759820362094280734554342006219007815201502818646307226386970211742533201055155999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 283833681718216776223112779210365049175468644347085008108794068243578541005235891535971076251539967755390467975116950174875840977690542550644177722554181305878453218101428223 rfl
  have hInt17 : (4604651235769954080510020850748635000270422882498670888146361797886567051940660274883152371360759820362094280734554342006219007815201502818646307226386970211742533201055155999 : Int) * 1099511627776 ≤ (1716809663696 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2665163916935417434471769818661619027056504174933112060736703125274228396175735414958366949924867087421843345755401917797327985444497608051099492782714657094121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G015082F00AtanPositive.hi) = N3.frac (1716809663696) 1099511627776 := root129_rup_cert (1716809663696 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G015082F00AtanValue.lo = N3.frac (858404831847) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G015082F00AtanValue.hi = N3.frac (107300603981) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1716809663694 : Int) * 549755813888 = (858404831847 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G015082F00AtanPositive.lo) = q11EdgeS000G015082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1716809663696 : Int) * 68719476736 = (107300603981 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G015082F00AtanPositive.hi) = q11EdgeS000G015082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G015082F00 : EV := ⟨⟨((260286525717 : Rat) / 1099511627776), ((260286525721 : Rat) / 1099511627776)⟩, ⟨((146624651375 : Rat) / 137438953472), ((1172997211001 : Rat) / 1099511627776)⟩, ⟨((858404831847 : Rat) / 549755813888), ((107300603981 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS000G015082F00AtU_exact : edge q11EdgeS000G015082F00U q11EdgeS000G015082Y = q11EdgeS000G015082F00 := by
  refine q11Edge082_exact q11EdgeS000G015082F00U q11EdgeS000G015082Y q11EdgeS000G015082F00LogArgument q11EdgeS000G015082F00AtanArgument q11EdgeS000G015082F00LogValue q11EdgeS000G015082F00AtanValue q11EdgeS000G015082F00
    q11EdgeS000G015082F00LogArgument_exact q11EdgeS000G015082F00AtanArgument_exact q11EdgeS000G015082F00LogValue_exact q11EdgeS000G015082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082F00U = N3.frac (14532247214512135595829) (5000706731023829605000) := rfl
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
  have hInt18 : (0 : Int) * 5000706731023829605000 ≤ (14532247214512135595829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14532247214512135595829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G015082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000141346204765921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000141346204765920 rfl
  have hInt22 : (0 : Int) * 1000141346204765921 ≤ (27225606190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27225606190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G015082F00LogValue.lo = N3.frac (146624651375) (68719476736) := rfl
  have hBridge25 : q11EdgeS000G015082F00LogValue.hi = N3.frac (1172997211001) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (146624651375 : Int) * (137438953472 : Int) = (146624651375 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F00LogValue.lo) = N3.frac (146624651375) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1172997211001 : Int) * (1099511627776 : Int) = (1172997211001 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F00LogValue.hi) = N3.frac (1172997211001) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G015082F00AtanValue.lo = N3.frac (858404831847) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G015082F00AtanValue.hi = N3.frac (107300603981) (68719476736) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((146624651375 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (9185697903 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F00LogValue.lo) - (1 : Rat)) = N3.frac (9185697903) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687291899732301336004851138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14532247214512135595829 : Int) * (9185697903 : Int) * (687291899732301336004851138560000 : Int) = (133488832764221715110658100846587 : Int) * 5000706731023829605000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS000G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F00LogValue.lo) - (1 : Rat))) = N3.frac (133488832764221715110658100846587) (687291899732301336004851138560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295574373326883350030319616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (27225606190000000 : Int) * (858404831847 : Int) * (4295574373326883350030319616 : Int) = (182582749245778065101015625 : Int) * 1000141346204765921 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G015082Y * q11EdgeS000G015082F00AtanValue.lo) = N3.frac (182582749245778065101015625) (4295574373326883350030319616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687291899732301336004851138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295574373326883350030319616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687291899732301336004851138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((133488832764221715110658100846587 : Int) * 4295574373326883350030319616 + (182582749245778065101015625 : Int) * 687291899732301336004851138560000) * (687291899732301336004851138560000 : Int) = (162702072643546205526820600846587 : Int) * 687291899732301336004851138560000 * 4295574373326883350030319616 := rfl
  have hBridge57 : ((q11EdgeS000G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082F00AtanValue.lo)) = N3.frac (162702072643546205526820600846587) (687291899732301336004851138560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1172997211001 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (73485583225 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F00LogValue.hi) - (1 : Rat)) = N3.frac (73485583225) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (219933407914336427521552364339200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14532247214512135595829 : Int) * (73485583225 : Int) * (219933407914336427521552364339200 : Int) = (42716426485132238723991077694741 : Int) * 5000706731023829605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F00LogValue.hi) - (1 : Rat))) = N3.frac (42716426485132238723991077694741) (219933407914336427521552364339200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (536946796665860418753789952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (27225606190000000 : Int) * (107300603981 : Int) * (536946796665860418753789952 : Int) = (22822843655748845643671875 : Int) * 1000141346204765921 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS000G015082Y * q11EdgeS000G015082F00AtanValue.hi) = N3.frac (22822843655748845643671875) (536946796665860418753789952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (219933407914336427521552364339200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (536946796665860418753789952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (219933407914336427521552364339200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((42716426485132238723991077694741 : Int) * 536946796665860418753789952 + (22822843655748845643671875 : Int) * 219933407914336427521552364339200) * (219933407914336427521552364339200 : Int) = (52064663246526965899639077694741 : Int) * 219933407914336427521552364339200 * 536946796665860418753789952 := rfl
  have hBridge77 : ((q11EdgeS000G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082F00AtanValue.hi)) = N3.frac (52064663246526965899639077694741) (219933407914336427521552364339200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687291899732301336004851138560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (260286525717 : Int) * 687291899732301336004851138560000 ≤ (162702072643546205526820600846587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77050750242622549207065676480512 rfl
  have hInt80 : (162702072643546205526820600846587 : Int) * 1099511627776 < ((260286525717 : Int)+1) * 687291899732301336004851138560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 610241149489678786797785462079487 rfl
  have hBridge81 : (rdn ((q11EdgeS000G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082F00AtanValue.lo))) = N3.frac (260286525717) 1099511627776 := root129_rdn_cert (260286525717 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (219933407914336427521552364339200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((260286525721 : Int)-1) * 219933407914336427521552364339200 < (52064663246526965899639077694741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15964956169151232142018940502015 rfl
  have hInt84 : (52064663246526965899639077694741 : Int) * 1099511627776 ≤ (260286525721 : Int) * 219933407914336427521552364339200 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203968451745185195379533423837184 rfl
  have hBridge85 : (rup ((q11EdgeS000G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082F00AtanValue.hi))) = N3.frac (260286525721) 1099511627776 := root129_rup_cert (260286525721 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G015082F00.g.lo = N3.frac (260286525717) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (260286525717 : Int) * 1099511627776 = (260286525717 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082F00AtanValue.lo))) = q11EdgeS000G015082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G015082F00.g.hi = N3.frac (260286525721) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (260286525721 : Int) * 1099511627776 = (260286525721 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082F00AtanValue.hi))) = q11EdgeS000G015082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G015082F00.l.lo = N3.frac (146624651375) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (146624651375 : Int) * 137438953472 = (146624651375 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F00LogValue.lo) = q11EdgeS000G015082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G015082F00.l.hi = N3.frac (1172997211001) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1172997211001 : Int) * 1099511627776 = (1172997211001 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F00LogValue.hi) = q11EdgeS000G015082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G015082F00.a.lo = N3.frac (858404831847) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (858404831847 : Int) * 549755813888 = (858404831847 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G015082F00AtanValue.lo = q11EdgeS000G015082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G015082F00.a.hi = N3.frac (107300603981) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (107300603981 : Int) * 68719476736 = (107300603981 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS000G015082F00AtanValue.hi = q11EdgeS000G015082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G015082F00_exact : edge (q11EdgeS000G015082X + frequencyEdge 0) q11EdgeS000G015082Y = q11EdgeS000G015082F00 := by
  rw [q11EdgeS000G015082F00U_exact]
  exact q11EdgeS000G015082F00AtU_exact

end Li2Lean.P0.Q11Data
end
