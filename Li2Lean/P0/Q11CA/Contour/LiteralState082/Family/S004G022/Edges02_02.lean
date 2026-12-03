/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G022.Coordinates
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
def q11EdgeS004G022082P02U : Rat := ((9002772954605417978269 : Rat) / 5813945009834792405000)
def q11EdgeS004G022082P02LogArgument : Rat := ((102391966002547941572920056801663323356236361 : Rat) / 33801956577382884354898591649445684025000000)
def q11EdgeS004G022082P02AtanArgument : Rat := ((9002772954605417978269 : Rat) / 4619745136950000000000)
theorem q11EdgeS004G022082P02U_exact : q11EdgeS004G022082X - pinnedEdge 2 = q11EdgeS004G022082P02U := by
  have hBridge1 : q11EdgeS004G022082X = N3.frac (11909745459522814180769) (5813945009834792405000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11909745459522814180769 : Int) * 32 - (16 : Int) * 5813945009834792405000) * (5813945009834792405000 : Int) = (9002772954605417978269 : Int) * 5813945009834792405000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G022082X - pinnedEdge 2) = N3.frac (9002772954605417978269) (5813945009834792405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G022082P02U = N3.frac (9002772954605417978269) (5813945009834792405000) := rfl
  have hInt9 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9002772954605417978269 : Int) * 5813945009834792405000 = (9002772954605417978269 : Int) * 5813945009834792405000 := rfl
  have hBridge12 : (q11EdgeS004G022082X - pinnedEdge 2) = q11EdgeS004G022082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G022082P02LogArgument_exact : q11EdgeS004G022082P02U ^ 2 + q11EdgeS004G022082Y ^ 2 = q11EdgeS004G022082P02LogArgument := by
  have hBridge1 : q11EdgeS004G022082P02U = N3.frac (9002772954605417978269) (5813945009834792405000) := rfl
  have hInt2 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9002772954605417978269 : Int) * (9002772954605417978269 : Int) * (33801956577382884354898591649445684025000000 : Int) = (81049920872174767317617556801663323356236361 : Int) * 5813945009834792405000 * 5813945009834792405000 := rfl
  have hBridge6 : (q11EdgeS004G022082P02U * q11EdgeS004G022082P02U) = N3.frac (81049920872174767317617556801663323356236361) (33801956577382884354898591649445684025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P02U ^ 2) = (q11EdgeS004G022082P02U * q11EdgeS004G022082P02U) := pow_two q11EdgeS004G022082P02U
  have hBridge8 : (q11EdgeS004G022082P02U ^ 2) = N3.frac (81049920872174767317617556801663323356236361) (33801956577382884354898591649445684025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
  have hInt10 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1352078263095315374195943665977827361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (923949027390000000 : Int) * (923949027390000000 : Int) * (1352078263095315374195943665977827361 : Int) = (853681805214926970212100000000000000 : Int) * 1162789001966958481 * 1162789001966958481 := rfl
  have hBridge14 : (q11EdgeS004G022082Y * q11EdgeS004G022082Y) = N3.frac (853681805214926970212100000000000000) (1352078263095315374195943665977827361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G022082Y ^ 2) = (q11EdgeS004G022082Y * q11EdgeS004G022082Y) := pow_two q11EdgeS004G022082Y
  have hBridge16 : (q11EdgeS004G022082Y ^ 2) = N3.frac (853681805214926970212100000000000000) (1352078263095315374195943665977827361) := hBridge15.trans hBridge14
  have hInt17 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1352078263095315374195943665977827361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((81049920872174767317617556801663323356236361 : Int) * 1352078263095315374195943665977827361 + (853681805214926970212100000000000000 : Int) * 33801956577382884354898591649445684025000000) * (33801956577382884354898591649445684025000000 : Int) = (102391966002547941572920056801663323356236361 : Int) * 33801956577382884354898591649445684025000000 * 1352078263095315374195943665977827361 := rfl
  have hBridge21 : ((q11EdgeS004G022082P02U ^ 2) + (q11EdgeS004G022082Y ^ 2)) = N3.frac (102391966002547941572920056801663323356236361) (33801956577382884354898591649445684025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G022082P02LogArgument = N3.frac (102391966002547941572920056801663323356236361) (33801956577382884354898591649445684025000000) := rfl
  have hInt23 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (102391966002547941572920056801663323356236361 : Int) * 33801956577382884354898591649445684025000000 = (102391966002547941572920056801663323356236361 : Int) * 33801956577382884354898591649445684025000000 := rfl
  have hBridge26 : ((q11EdgeS004G022082P02U ^ 2) + (q11EdgeS004G022082Y ^ 2)) = q11EdgeS004G022082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G022082P02AtanArgument_exact : q11EdgeS004G022082P02U / q11EdgeS004G022082Y = q11EdgeS004G022082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G022082P02U = N3.frac (9002772954605417978269) (5813945009834792405000) := rfl
  have hBridge2 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923949027390000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9002772954605417978269 : Int) * 1162789001966958481 * (4619745136950000000000 : Int) = (9002772954605417978269 : Int) * 5813945009834792405000 * (923949027390000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G022082P02U / q11EdgeS004G022082Y) = N3.frac (9002772954605417978269) (4619745136950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G022082P02AtanArgument = N3.frac (9002772954605417978269) (4619745136950000000000) := rfl
  have hInt10 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9002772954605417978269 : Int) * 4619745136950000000000 = (9002772954605417978269 : Int) * 4619745136950000000000 := rfl
  have hBridge13 : (q11EdgeS004G022082P02U / q11EdgeS004G022082Y) = q11EdgeS004G022082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G022082P02LogK : Int := 2
def q11EdgeS004G022082P02LogDown : Rat := ((104081583407 : Rat) / 137438953472)
def q11EdgeS004G022082P02LogUp : Rat := ((832652667257 : Rat) / 1099511627776)
def q11EdgeS004G022082P02LogY : Rat := ((-33357370065 : Rat) / 241520536879)
theorem q11EdgeS004G022082P02LogK_exact : logRed q11EdgeS004G022082P02LogArgument = q11EdgeS004G022082P02LogK := by
  have hBridge1 : q11EdgeS004G022082P02LogArgument = N3.frac (102391966002547941572920056801663323356236361) (33801956577382884354898591649445684025000000) := rfl
  have hInt2 : (33801956577382884354898591649445684025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7202219377463888045651033585831736535082759 : Int) * 102391966002547941572920056801663323356236361 + (21816766729225572737535948206488295571571356 : Int) * 33801956577382884354898591649445684025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G022082P02LogArgument.num = (102391966002547941572920056801663323356236361 : Int) ∧ q11EdgeS004G022082P02LogArgument.den = (33801956577382884354898591649445684025000000 : Nat) := N3.canonical hInt2 (-7202219377463888045651033585831736535082759) (21816766729225572737535948206488295571571356) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 102391966002547941572920056801663323356236361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (102391966002547941572920056801663323356236361 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 102391966002547941572920056801663323356236361 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 33801956577382884354898591649445684025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (33801956577382884354898591649445684025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 33801956577382884354898591649445684025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (135207826309531537419594366597782736100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (102391966002547941572920056801663323356236361 : Int) * 1 * (135207826309531537419594366597782736100000000 : Int) = (102391966002547941572920056801663323356236361 : Int) * 33801956577382884354898591649445684025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G022082P02LogArgument / pow2z (2 : Int)) = N3.frac (102391966002547941572920056801663323356236361) (135207826309531537419594366597782736100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (135207826309531537419594366597782736100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135207826309531537419594366597782736099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (102391966002547941572920056801663323356236361 : Int) * 3 ≤ (4 : Int) * 135207826309531537419594366597782736100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233655407230482324959617295986140974331290917 rfl
  have hBridge42 : (q11EdgeS004G022082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (135207826309531537419594366597782736100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135207826309531537419594366597782736099999999 rfl
  have hInt45 : (2 : Int) * 135207826309531537419594366597782736100000000 ≤ (102391966002547941572920056801663323356236361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36760245388580749879571437209424497868709083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G022082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G022082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G022082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 102391966002547941572920056801663323356236361 : Int) - (Nat.log2 33801956577382884354898591649445684025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G022082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G022082P02LogDown_exact : rdn (q11EdgeS004G022082P02LogArgument / pow2z q11EdgeS004G022082P02LogK) = q11EdgeS004G022082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G022082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G022082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G022082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P02LogArgument = N3.frac (102391966002547941572920056801663323356236361) (33801956577382884354898591649445684025000000) := rfl
  have hInt10 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (135207826309531537419594366597782736100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (102391966002547941572920056801663323356236361 : Int) * 1 * (135207826309531537419594366597782736100000000 : Int) = (102391966002547941572920056801663323356236361 : Int) * 33801956577382884354898591649445684025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P02LogArgument / pow2z q11EdgeS004G022082P02LogK) = N3.frac (102391966002547941572920056801663323356236361) (135207826309531537419594366597782736100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (135207826309531537419594366597782736100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (832652667256 : Int) * 135207826309531537419594366597782736100000000 ≤ (102391966002547941572920056801663323356236361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128933314043852470279551698478721662508763136 rfl
  have hInt18 : (102391966002547941572920056801663323356236361 : Int) * 1099511627776 < ((832652667256 : Int)+1) * 135207826309531537419594366597782736100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6274512265679067140042668119061073591236863 rfl
  have hBridge19 : (rdn (q11EdgeS004G022082P02LogArgument / pow2z q11EdgeS004G022082P02LogK)) = N3.frac (832652667256) 1099511627776 := root129_rdn_cert (832652667256 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G022082P02LogDown = N3.frac (104081583407) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (832652667256 : Int) * 137438953472 = (104081583407 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G022082P02LogArgument / pow2z q11EdgeS004G022082P02LogK)) = q11EdgeS004G022082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G022082P02LogUp_exact : rup (q11EdgeS004G022082P02LogArgument / pow2z q11EdgeS004G022082P02LogK) = q11EdgeS004G022082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G022082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G022082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G022082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P02LogArgument = N3.frac (102391966002547941572920056801663323356236361) (33801956577382884354898591649445684025000000) := rfl
  have hInt10 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (135207826309531537419594366597782736100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (102391966002547941572920056801663323356236361 : Int) * 1 * (135207826309531537419594366597782736100000000 : Int) = (102391966002547941572920056801663323356236361 : Int) * 33801956577382884354898591649445684025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P02LogArgument / pow2z q11EdgeS004G022082P02LogK) = N3.frac (102391966002547941572920056801663323356236361) (135207826309531537419594366597782736100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (135207826309531537419594366597782736100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((832652667257 : Int)-1) * 135207826309531537419594366597782736100000000 < (102391966002547941572920056801663323356236361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128933314043852470279551698478721662508763135 rfl
  have hInt18 : (102391966002547941572920056801663323356236361 : Int) * 1099511627776 ≤ (832652667257 : Int) * 135207826309531537419594366597782736100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6274512265679067140042668119061073591236864 rfl
  have hBridge19 : (rup (q11EdgeS004G022082P02LogArgument / pow2z q11EdgeS004G022082P02LogK)) = N3.frac (832652667257) 1099511627776 := root129_rup_cert (832652667257 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G022082P02LogUp = N3.frac (832652667257) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (832652667257 : Int) * 1099511627776 = (832652667257 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G022082P02LogArgument / pow2z q11EdgeS004G022082P02LogK)) = q11EdgeS004G022082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G022082P02LogY_exact : logCoordinate q11EdgeS004G022082P02LogDown = q11EdgeS004G022082P02LogY := by
  have hBridge1 : q11EdgeS004G022082P02LogDown = N3.frac (104081583407) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((104081583407 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-33357370065 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS004G022082P02LogDown - (1 : Rat)) = N3.frac (-33357370065) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((104081583407 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (241520536879 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS004G022082P02LogDown + (1 : Rat)) = N3.frac (241520536879) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (241520536879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (241520536879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-33357370065 : Int) * 137438953472 * (241520536879 : Int) = (-33357370065 : Int) * 137438953472 * (241520536879 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G022082P02LogDown - (1 : Rat)) / (q11EdgeS004G022082P02LogDown + (1 : Rat))) = N3.frac (-33357370065) (241520536879) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G022082P02LogDown = ((q11EdgeS004G022082P02LogDown - (1 : Rat)) / (q11EdgeS004G022082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G022082P02LogDown = N3.frac (-33357370065) (241520536879) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G022082P02LogY = N3.frac (-33357370065) (241520536879) := rfl
  have hInt23 : (241520536879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (241520536879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-33357370065 : Int) * 241520536879 = (-33357370065 : Int) * 241520536879 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G022082P02LogDown = q11EdgeS004G022082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G022082P02LogH0 : Rat := ((52337856819353980394635244917982410477058621062580706699210705243523285133734284104995296843519467405303430792308252 : Rat) / 52003356944944294578826252587707239067749574087022191010746295657053858440463078888156338812852570850208121827018477)
def q11EdgeS004G022082P02LogH1 : Rat := ((901848542470551350081695028240324824237794744413618572178236394436728739378400855750094603117 : Rat) / 2674511706754541905344330438992429394704957208278231478879836172705320949320998202329686553191)
def q11EdgeS004G022082P02LogH2 : Rat := ((15494605890502353758606017181603621530062422037136328663511470624823392 : Rat) / 76416144497277927730131499284919292103159667735605236395746307897567585)
def q11EdgeS004G022082P02LogH3 : Rat := ((37993044914940789250152642287627942871349119991 : Rat) / 262003435995344487715960349987252667910040477837)
def q11EdgeS004G022082P02LogH4 : Rat := ((651668294316404612605076 : Rat) / 5774884803697719507003459)
def q11EdgeS004G022082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G022082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G022082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G022082P02LogP1 : Rat := ((1112714137653358104225 : Rat) / 58332169734320399060641)
def q11EdgeS004G022082P02LogP2 : Rat := ((1238132752133656367616230670006485962850625 : Rat) / 3402642025913564775531952597237047635195330881)
def q11EdgeS004G022082P02LogP3 : Rat := ((1377687817590780421459576405332538965451686493927783126856390625 : Rat) / 198483492200721890208133764376413745722492643469104510118821578954721)
def q11EdgeS004G022082P02LogP4 : Rat := ((1532972711906062156535878743248233640621053991458865600824863575051599687576062890625 : Rat) / 11577972756513168421404027874426101275779035533671997744068554860196194585805187023072236161)
def q11EdgeS004G022082P02LogP5 : Rat := ((1705760409174683722457781082209399801081165686152598795501758332080273938470637619627821001333123525390625 : Rat) / 675368272012263565958782501139055052827916546584703779360341502039660499226793232313718685881202218833871712039201)
def q11EdgeS004G022082P02LogP6 : Rat := ((1898023722738047467682989049594540258420403271930784337101761787549308711671012419721755197675862172568077669012592402587890625 : Rat) / 39395696676194027418991269921797710535817346440410507957905606252828279381734952797325149580001768742968682395285981408712996450968187841)
theorem q11EdgeS004G022082P02LogH6_exact : hsum (q11EdgeS004G022082P02LogY ^ 2) 6 0 = q11EdgeS004G022082P02LogH6 := by
  have hBridge1 : q11EdgeS004G022082P02LogY = N3.frac (-33357370065) (241520536879) := rfl
  have hInt2 : (241520536879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (241520536879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (58332169734320399060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-33357370065 : Int) * (-33357370065 : Int) * (58332169734320399060641 : Int) = (1112714137653358104225 : Int) * 241520536879 * 241520536879 := rfl
  have hBridge6 : (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogY) = N3.frac (1112714137653358104225) (58332169734320399060641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P02LogY ^ 2) = (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogY) := pow_two q11EdgeS004G022082P02LogY
  have hBridge8 : (q11EdgeS004G022082P02LogY ^ 2) = N3.frac (1112714137653358104225) (58332169734320399060641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G022082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G022082P02LogH5_exact : hsum (q11EdgeS004G022082P02LogY ^ 2) 5 1 = q11EdgeS004G022082P02LogH5 := by
  have hBridge1 : q11EdgeS004G022082P02LogY = N3.frac (-33357370065) (241520536879) := rfl
  have hInt2 : (241520536879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (241520536879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (58332169734320399060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-33357370065 : Int) * (-33357370065 : Int) * (58332169734320399060641 : Int) = (1112714137653358104225 : Int) * 241520536879 * 241520536879 := rfl
  have hBridge6 : (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogY) = N3.frac (1112714137653358104225) (58332169734320399060641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P02LogY ^ 2) = (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogY) := pow_two q11EdgeS004G022082P02LogY
  have hBridge8 : (q11EdgeS004G022082P02LogY ^ 2) = N3.frac (1112714137653358104225) (58332169734320399060641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (58332169734320399060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1112714137653358104225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 58332169734320399060641 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G022082P02LogY ^ 2) * q11EdgeS004G022082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G022082P02LogY ^ 2) * q11EdgeS004G022082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G022082P02LogY ^ 2) * q11EdgeS004G022082P02LogH6)) = q11EdgeS004G022082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P02LogY ^ 2) 5 0 q11EdgeS004G022082P02LogH6 q11EdgeS004G022082P02LogH5 q11EdgeS004G022082P02LogH6_exact hBridge32
theorem q11EdgeS004G022082P02LogH4_exact : hsum (q11EdgeS004G022082P02LogY ^ 2) 4 2 = q11EdgeS004G022082P02LogH4 := by
  have hBridge1 : q11EdgeS004G022082P02LogY = N3.frac (-33357370065) (241520536879) := rfl
  have hInt2 : (241520536879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (241520536879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (58332169734320399060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-33357370065 : Int) * (-33357370065 : Int) * (58332169734320399060641 : Int) = (1112714137653358104225 : Int) * 241520536879 * 241520536879 := rfl
  have hBridge6 : (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogY) = N3.frac (1112714137653358104225) (58332169734320399060641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P02LogY ^ 2) = (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogY) := pow_two q11EdgeS004G022082P02LogY
  have hBridge8 : (q11EdgeS004G022082P02LogY ^ 2) = N3.frac (1112714137653358104225) (58332169734320399060641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P02LogH4 = N3.frac (651668294316404612605076) (5774884803697719507003459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (58332169734320399060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (641653867077524389667051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1112714137653358104225 : Int) * (1 : Int) * (641653867077524389667051 : Int) = (1112714137653358104225 : Int) * 58332169734320399060641 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G022082P02LogY ^ 2) * q11EdgeS004G022082P02LogH5) = N3.frac (1112714137653358104225) (641653867077524389667051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (641653867077524389667051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5774884803697719507003459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 641653867077524389667051 + (1112714137653358104225 : Int) * 9) * (5774884803697719507003459 : Int) = (651668294316404612605076 : Int) * 9 * 641653867077524389667051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G022082P02LogY ^ 2) * q11EdgeS004G022082P02LogH5)) = N3.frac (651668294316404612605076) (5774884803697719507003459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5774884803697719507003459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5774884803697719507003459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (651668294316404612605076 : Int) * 5774884803697719507003459 = (651668294316404612605076 : Int) * 5774884803697719507003459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G022082P02LogY ^ 2) * q11EdgeS004G022082P02LogH5)) = q11EdgeS004G022082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P02LogY ^ 2) 4 1 q11EdgeS004G022082P02LogH5 q11EdgeS004G022082P02LogH4 q11EdgeS004G022082P02LogH5_exact hBridge32
theorem q11EdgeS004G022082P02LogH3_exact : hsum (q11EdgeS004G022082P02LogY ^ 2) 3 3 = q11EdgeS004G022082P02LogH3 := by
  have hBridge1 : q11EdgeS004G022082P02LogY = N3.frac (-33357370065) (241520536879) := rfl
  have hInt2 : (241520536879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (241520536879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (58332169734320399060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-33357370065 : Int) * (-33357370065 : Int) * (58332169734320399060641 : Int) = (1112714137653358104225 : Int) * 241520536879 * 241520536879 := rfl
  have hBridge6 : (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogY) = N3.frac (1112714137653358104225) (58332169734320399060641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P02LogY ^ 2) = (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogY) := pow_two q11EdgeS004G022082P02LogY
  have hBridge8 : (q11EdgeS004G022082P02LogY ^ 2) = N3.frac (1112714137653358104225) (58332169734320399060641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P02LogH3 = N3.frac (37993044914940789250152642287627942871349119991) (262003435995344487715960349987252667910040477837) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P02LogH4 = N3.frac (651668294316404612605076) (5774884803697719507003459) := rfl
  have hInt19 : (58332169734320399060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5774884803697719507003459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37429062285049212530851478569607523987148639691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1112714137653358104225 : Int) * (651668294316404612605076 : Int) * (37429062285049212530851478569607523987148639691 : Int) = (80568947127368102757309102574345554885782900 : Int) * 58332169734320399060641 * 5774884803697719507003459 := rfl
  have hBridge23 : ((q11EdgeS004G022082P02LogY ^ 2) * q11EdgeS004G022082P02LogH4) = N3.frac (80568947127368102757309102574345554885782900) (37429062285049212530851478569607523987148639691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37429062285049212530851478569607523987148639691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (262003435995344487715960349987252667910040477837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37429062285049212530851478569607523987148639691 + (80568947127368102757309102574345554885782900 : Int) * 7) * (262003435995344487715960349987252667910040477837 : Int) = (37993044914940789250152642287627942871349119991 : Int) * 7 * 37429062285049212530851478569607523987148639691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G022082P02LogY ^ 2) * q11EdgeS004G022082P02LogH4)) = N3.frac (37993044914940789250152642287627942871349119991) (262003435995344487715960349987252667910040477837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (262003435995344487715960349987252667910040477837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (262003435995344487715960349987252667910040477837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37993044914940789250152642287627942871349119991 : Int) * 262003435995344487715960349987252667910040477837 = (37993044914940789250152642287627942871349119991 : Int) * 262003435995344487715960349987252667910040477837 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G022082P02LogY ^ 2) * q11EdgeS004G022082P02LogH4)) = q11EdgeS004G022082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P02LogY ^ 2) 3 2 q11EdgeS004G022082P02LogH4 q11EdgeS004G022082P02LogH3 q11EdgeS004G022082P02LogH4_exact hBridge32
theorem q11EdgeS004G022082P02LogH2_exact : hsum (q11EdgeS004G022082P02LogY ^ 2) 2 4 = q11EdgeS004G022082P02LogH2 := by
  have hBridge1 : q11EdgeS004G022082P02LogY = N3.frac (-33357370065) (241520536879) := rfl
  have hInt2 : (241520536879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (241520536879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (58332169734320399060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-33357370065 : Int) * (-33357370065 : Int) * (58332169734320399060641 : Int) = (1112714137653358104225 : Int) * 241520536879 * 241520536879 := rfl
  have hBridge6 : (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogY) = N3.frac (1112714137653358104225) (58332169734320399060641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P02LogY ^ 2) = (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogY) := pow_two q11EdgeS004G022082P02LogY
  have hBridge8 : (q11EdgeS004G022082P02LogY ^ 2) = N3.frac (1112714137653358104225) (58332169734320399060641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P02LogH2 = N3.frac (15494605890502353758606017181603621530062422037136328663511470624823392) (76416144497277927730131499284919292103159667735605236395746307897567585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P02LogH3 = N3.frac (37993044914940789250152642287627942871349119991) (262003435995344487715960349987252667910040477837) := rfl
  have hInt19 : (58332169734320399060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (262003435995344487715960349987252667910040477837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15283228899455585546026299856983858420631933547121047279149261579513517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1112714137653358104225 : Int) * (37993044914940789250152642287627942871349119991 : Int) * (15283228899455585546026299856983858420631933547121047279149261579513517 : Int) = (42275398209353642515943464923952621886097698003056276872441809061975 : Int) * 58332169734320399060641 * 262003435995344487715960349987252667910040477837 := rfl
  have hBridge23 : ((q11EdgeS004G022082P02LogY ^ 2) * q11EdgeS004G022082P02LogH3) = N3.frac (42275398209353642515943464923952621886097698003056276872441809061975) (15283228899455585546026299856983858420631933547121047279149261579513517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15283228899455585546026299856983858420631933547121047279149261579513517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (76416144497277927730131499284919292103159667735605236395746307897567585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15283228899455585546026299856983858420631933547121047279149261579513517 + (42275398209353642515943464923952621886097698003056276872441809061975 : Int) * 5) * (76416144497277927730131499284919292103159667735605236395746307897567585 : Int) = (15494605890502353758606017181603621530062422037136328663511470624823392 : Int) * 5 * 15283228899455585546026299856983858420631933547121047279149261579513517 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G022082P02LogY ^ 2) * q11EdgeS004G022082P02LogH3)) = N3.frac (15494605890502353758606017181603621530062422037136328663511470624823392) (76416144497277927730131499284919292103159667735605236395746307897567585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (76416144497277927730131499284919292103159667735605236395746307897567585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76416144497277927730131499284919292103159667735605236395746307897567585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15494605890502353758606017181603621530062422037136328663511470624823392 : Int) * 76416144497277927730131499284919292103159667735605236395746307897567585 = (15494605890502353758606017181603621530062422037136328663511470624823392 : Int) * 76416144497277927730131499284919292103159667735605236395746307897567585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G022082P02LogY ^ 2) * q11EdgeS004G022082P02LogH3)) = q11EdgeS004G022082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P02LogY ^ 2) 2 3 q11EdgeS004G022082P02LogH3 q11EdgeS004G022082P02LogH2 q11EdgeS004G022082P02LogH3_exact hBridge32
theorem q11EdgeS004G022082P02LogH1_exact : hsum (q11EdgeS004G022082P02LogY ^ 2) 1 5 = q11EdgeS004G022082P02LogH1 := by
  have hBridge1 : q11EdgeS004G022082P02LogY = N3.frac (-33357370065) (241520536879) := rfl
  have hInt2 : (241520536879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (241520536879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (58332169734320399060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-33357370065 : Int) * (-33357370065 : Int) * (58332169734320399060641 : Int) = (1112714137653358104225 : Int) * 241520536879 * 241520536879 := rfl
  have hBridge6 : (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogY) = N3.frac (1112714137653358104225) (58332169734320399060641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P02LogY ^ 2) = (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogY) := pow_two q11EdgeS004G022082P02LogY
  have hBridge8 : (q11EdgeS004G022082P02LogY ^ 2) = N3.frac (1112714137653358104225) (58332169734320399060641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P02LogH1 = N3.frac (901848542470551350081695028240324824237794744413618572178236394436728739378400855750094603117) (2674511706754541905344330438992429394704957208278231478879836172705320949320998202329686553191) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P02LogH2 = N3.frac (15494605890502353758606017181603621530062422037136328663511470624823392) (76416144497277927730131499284919292103159667735605236395746307897567585) := rfl
  have hInt19 : (58332169734320399060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (76416144497277927730131499284919292103159667735605236395746307897567585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (891503902251513968448110146330809798234985736092743826293278724235106983106999400776562184397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1112714137653358104225 : Int) * (15494605890502353758606017181603621530062422037136328663511470624823392 : Int) * (891503902251513968448110146330809798234985736092743826293278724235106983106999400776562184397 : Int) = (3448213406345793877861627303171675334269669440291581961652556733873918757133818324510806240 : Int) * 58332169734320399060641 * 76416144497277927730131499284919292103159667735605236395746307897567585 := rfl
  have hBridge23 : ((q11EdgeS004G022082P02LogY ^ 2) * q11EdgeS004G022082P02LogH2) = N3.frac (3448213406345793877861627303171675334269669440291581961652556733873918757133818324510806240) (891503902251513968448110146330809798234985736092743826293278724235106983106999400776562184397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (891503902251513968448110146330809798234985736092743826293278724235106983106999400776562184397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2674511706754541905344330438992429394704957208278231478879836172705320949320998202329686553191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 891503902251513968448110146330809798234985736092743826293278724235106983106999400776562184397 + (3448213406345793877861627303171675334269669440291581961652556733873918757133818324510806240 : Int) * 3) * (2674511706754541905344330438992429394704957208278231478879836172705320949320998202329686553191 : Int) = (901848542470551350081695028240324824237794744413618572178236394436728739378400855750094603117 : Int) * 3 * 891503902251513968448110146330809798234985736092743826293278724235106983106999400776562184397 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G022082P02LogY ^ 2) * q11EdgeS004G022082P02LogH2)) = N3.frac (901848542470551350081695028240324824237794744413618572178236394436728739378400855750094603117) (2674511706754541905344330438992429394704957208278231478879836172705320949320998202329686553191) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2674511706754541905344330438992429394704957208278231478879836172705320949320998202329686553191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2674511706754541905344330438992429394704957208278231478879836172705320949320998202329686553191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (901848542470551350081695028240324824237794744413618572178236394436728739378400855750094603117 : Int) * 2674511706754541905344330438992429394704957208278231478879836172705320949320998202329686553191 = (901848542470551350081695028240324824237794744413618572178236394436728739378400855750094603117 : Int) * 2674511706754541905344330438992429394704957208278231478879836172705320949320998202329686553191 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G022082P02LogY ^ 2) * q11EdgeS004G022082P02LogH2)) = q11EdgeS004G022082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P02LogY ^ 2) 1 4 q11EdgeS004G022082P02LogH2 q11EdgeS004G022082P02LogH1 q11EdgeS004G022082P02LogH2_exact hBridge32
theorem q11EdgeS004G022082P02LogH0_exact : hsum (q11EdgeS004G022082P02LogY ^ 2) 0 6 = q11EdgeS004G022082P02LogH0 := by
  have hBridge1 : q11EdgeS004G022082P02LogY = N3.frac (-33357370065) (241520536879) := rfl
  have hInt2 : (241520536879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (241520536879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (58332169734320399060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-33357370065 : Int) * (-33357370065 : Int) * (58332169734320399060641 : Int) = (1112714137653358104225 : Int) * 241520536879 * 241520536879 := rfl
  have hBridge6 : (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogY) = N3.frac (1112714137653358104225) (58332169734320399060641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P02LogY ^ 2) = (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogY) := pow_two q11EdgeS004G022082P02LogY
  have hBridge8 : (q11EdgeS004G022082P02LogY ^ 2) = N3.frac (1112714137653358104225) (58332169734320399060641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P02LogH0 = N3.frac (52337856819353980394635244917982410477058621062580706699210705243523285133734284104995296843519467405303430792308252) (52003356944944294578826252587707239067749574087022191010746295657053858440463078888156338812852570850208121827018477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P02LogH1 = N3.frac (901848542470551350081695028240324824237794744413618572178236394436728739378400855750094603117) (2674511706754541905344330438992429394704957208278231478879836172705320949320998202329686553191) := rfl
  have hInt19 : (58332169734320399060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2674511706754541905344330438992429394704957208278231478879836172705320949320998202329686553191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52003356944944294578826252587707239067749574087022191010746295657053858440463078888156338812852570850208121827018477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1112714137653358104225 : Int) * (901848542470551350081695028240324824237794744413618572178236394436728739378400855750094603117 : Int) * (52003356944944294578826252587707239067749574087022191010746295657053858440463078888156338812852570850208121827018477 : Int) = (334499874409685815808992330275171409309046975558515688464409586469426693271205216838958030666896555095308965289775 : Int) * 58332169734320399060641 * 2674511706754541905344330438992429394704957208278231478879836172705320949320998202329686553191 := rfl
  have hBridge23 : ((q11EdgeS004G022082P02LogY ^ 2) * q11EdgeS004G022082P02LogH1) = N3.frac (334499874409685815808992330275171409309046975558515688464409586469426693271205216838958030666896555095308965289775) (52003356944944294578826252587707239067749574087022191010746295657053858440463078888156338812852570850208121827018477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52003356944944294578826252587707239067749574087022191010746295657053858440463078888156338812852570850208121827018477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52003356944944294578826252587707239067749574087022191010746295657053858440463078888156338812852570850208121827018477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52003356944944294578826252587707239067749574087022191010746295657053858440463078888156338812852570850208121827018477 + (334499874409685815808992330275171409309046975558515688464409586469426693271205216838958030666896555095308965289775 : Int) * 1) * (52003356944944294578826252587707239067749574087022191010746295657053858440463078888156338812852570850208121827018477 : Int) = (52337856819353980394635244917982410477058621062580706699210705243523285133734284104995296843519467405303430792308252 : Int) * 1 * 52003356944944294578826252587707239067749574087022191010746295657053858440463078888156338812852570850208121827018477 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G022082P02LogY ^ 2) * q11EdgeS004G022082P02LogH1)) = N3.frac (52337856819353980394635244917982410477058621062580706699210705243523285133734284104995296843519467405303430792308252) (52003356944944294578826252587707239067749574087022191010746295657053858440463078888156338812852570850208121827018477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52003356944944294578826252587707239067749574087022191010746295657053858440463078888156338812852570850208121827018477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52003356944944294578826252587707239067749574087022191010746295657053858440463078888156338812852570850208121827018477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52337856819353980394635244917982410477058621062580706699210705243523285133734284104995296843519467405303430792308252 : Int) * 52003356944944294578826252587707239067749574087022191010746295657053858440463078888156338812852570850208121827018477 = (52337856819353980394635244917982410477058621062580706699210705243523285133734284104995296843519467405303430792308252 : Int) * 52003356944944294578826252587707239067749574087022191010746295657053858440463078888156338812852570850208121827018477 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G022082P02LogY ^ 2) * q11EdgeS004G022082P02LogH1)) = q11EdgeS004G022082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P02LogY ^ 2) 0 5 q11EdgeS004G022082P02LogH1 q11EdgeS004G022082P02LogH0 q11EdgeS004G022082P02LogH1_exact hBridge32
theorem q11EdgeS004G022082P02LogP0_exact : (q11EdgeS004G022082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G022082P02LogP0 := by
  have hBridge1 : q11EdgeS004G022082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G022082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G022082P02LogP1_exact : (q11EdgeS004G022082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G022082P02LogP1 := by
  have hBridge1 : q11EdgeS004G022082P02LogP1 = N3.frac (1112714137653358104225) (58332169734320399060641) := rfl
  have hBridge2 : q11EdgeS004G022082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G022082P02LogY = N3.frac (-33357370065) (241520536879) := rfl
  have hInt4 : (241520536879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (241520536879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58332169734320399060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-33357370065 : Int) * (-33357370065 : Int) * (58332169734320399060641 : Int) = (1112714137653358104225 : Int) * 241520536879 * 241520536879 := rfl
  have hBridge8 : (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogY) = N3.frac (1112714137653358104225) (58332169734320399060641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P02LogY ^ 2) = (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogY) := pow_two q11EdgeS004G022082P02LogY
  have hBridge10 : (q11EdgeS004G022082P02LogY ^ 2) = N3.frac (1112714137653358104225) (58332169734320399060641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (58332169734320399060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58332169734320399060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1112714137653358104225 : Int) * (58332169734320399060641 : Int) = (1112714137653358104225 : Int) * 1 * 58332169734320399060641 := rfl
  have hBridge15 : (q11EdgeS004G022082P02LogP0 * (q11EdgeS004G022082P02LogY ^ 2)) = N3.frac (1112714137653358104225) (58332169734320399060641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58332169734320399060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58332169734320399060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1112714137653358104225 : Int) * 58332169734320399060641 = (1112714137653358104225 : Int) * 58332169734320399060641 := rfl
  have hBridge19 : (q11EdgeS004G022082P02LogP0 * (q11EdgeS004G022082P02LogY ^ 2)) = q11EdgeS004G022082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P02LogY ^ 2) 0 q11EdgeS004G022082P02LogP0 q11EdgeS004G022082P02LogP1 q11EdgeS004G022082P02LogP0_exact hBridge19
theorem q11EdgeS004G022082P02LogP2_exact : (q11EdgeS004G022082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G022082P02LogP2 := by
  have hBridge1 : q11EdgeS004G022082P02LogP2 = N3.frac (1238132752133656367616230670006485962850625) (3402642025913564775531952597237047635195330881) := rfl
  have hBridge2 : q11EdgeS004G022082P02LogP1 = N3.frac (1112714137653358104225) (58332169734320399060641) := rfl
  have hBridge3 : q11EdgeS004G022082P02LogY = N3.frac (-33357370065) (241520536879) := rfl
  have hInt4 : (241520536879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (241520536879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58332169734320399060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-33357370065 : Int) * (-33357370065 : Int) * (58332169734320399060641 : Int) = (1112714137653358104225 : Int) * 241520536879 * 241520536879 := rfl
  have hBridge8 : (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogY) = N3.frac (1112714137653358104225) (58332169734320399060641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P02LogY ^ 2) = (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogY) := pow_two q11EdgeS004G022082P02LogY
  have hBridge10 : (q11EdgeS004G022082P02LogY ^ 2) = N3.frac (1112714137653358104225) (58332169734320399060641) := hBridge9.trans hBridge8
  have hInt11 : (58332169734320399060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (58332169734320399060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3402642025913564775531952597237047635195330881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1112714137653358104225 : Int) * (1112714137653358104225 : Int) * (3402642025913564775531952597237047635195330881 : Int) = (1238132752133656367616230670006485962850625 : Int) * 58332169734320399060641 * 58332169734320399060641 := rfl
  have hBridge15 : (q11EdgeS004G022082P02LogP1 * (q11EdgeS004G022082P02LogY ^ 2)) = N3.frac (1238132752133656367616230670006485962850625) (3402642025913564775531952597237047635195330881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3402642025913564775531952597237047635195330881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3402642025913564775531952597237047635195330881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1238132752133656367616230670006485962850625 : Int) * 3402642025913564775531952597237047635195330881 = (1238132752133656367616230670006485962850625 : Int) * 3402642025913564775531952597237047635195330881 := rfl
  have hBridge19 : (q11EdgeS004G022082P02LogP1 * (q11EdgeS004G022082P02LogY ^ 2)) = q11EdgeS004G022082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P02LogY ^ 2) 1 q11EdgeS004G022082P02LogP1 q11EdgeS004G022082P02LogP2 q11EdgeS004G022082P02LogP1_exact hBridge19
theorem q11EdgeS004G022082P02LogP3_exact : (q11EdgeS004G022082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G022082P02LogP3 := by
  have hBridge1 : q11EdgeS004G022082P02LogP3 = N3.frac (1377687817590780421459576405332538965451686493927783126856390625) (198483492200721890208133764376413745722492643469104510118821578954721) := rfl
  have hBridge2 : q11EdgeS004G022082P02LogP2 = N3.frac (1238132752133656367616230670006485962850625) (3402642025913564775531952597237047635195330881) := rfl
  have hBridge3 : q11EdgeS004G022082P02LogY = N3.frac (-33357370065) (241520536879) := rfl
  have hInt4 : (241520536879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (241520536879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58332169734320399060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-33357370065 : Int) * (-33357370065 : Int) * (58332169734320399060641 : Int) = (1112714137653358104225 : Int) * 241520536879 * 241520536879 := rfl
  have hBridge8 : (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogY) = N3.frac (1112714137653358104225) (58332169734320399060641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P02LogY ^ 2) = (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogY) := pow_two q11EdgeS004G022082P02LogY
  have hBridge10 : (q11EdgeS004G022082P02LogY ^ 2) = N3.frac (1112714137653358104225) (58332169734320399060641) := hBridge9.trans hBridge8
  have hInt11 : (3402642025913564775531952597237047635195330881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (58332169734320399060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (198483492200721890208133764376413745722492643469104510118821578954721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1238132752133656367616230670006485962850625 : Int) * (1112714137653358104225 : Int) * (198483492200721890208133764376413745722492643469104510118821578954721 : Int) = (1377687817590780421459576405332538965451686493927783126856390625 : Int) * 3402642025913564775531952597237047635195330881 * 58332169734320399060641 := rfl
  have hBridge15 : (q11EdgeS004G022082P02LogP2 * (q11EdgeS004G022082P02LogY ^ 2)) = N3.frac (1377687817590780421459576405332538965451686493927783126856390625) (198483492200721890208133764376413745722492643469104510118821578954721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (198483492200721890208133764376413745722492643469104510118821578954721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (198483492200721890208133764376413745722492643469104510118821578954721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1377687817590780421459576405332538965451686493927783126856390625 : Int) * 198483492200721890208133764376413745722492643469104510118821578954721 = (1377687817590780421459576405332538965451686493927783126856390625 : Int) * 198483492200721890208133764376413745722492643469104510118821578954721 := rfl
  have hBridge19 : (q11EdgeS004G022082P02LogP2 * (q11EdgeS004G022082P02LogY ^ 2)) = q11EdgeS004G022082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P02LogY ^ 2) 2 q11EdgeS004G022082P02LogP2 q11EdgeS004G022082P02LogP3 q11EdgeS004G022082P02LogP2_exact hBridge19
theorem q11EdgeS004G022082P02LogP4_exact : (q11EdgeS004G022082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G022082P02LogP4 := by
  have hBridge1 : q11EdgeS004G022082P02LogP4 = N3.frac (1532972711906062156535878743248233640621053991458865600824863575051599687576062890625) (11577972756513168421404027874426101275779035533671997744068554860196194585805187023072236161) := rfl
  have hBridge2 : q11EdgeS004G022082P02LogP3 = N3.frac (1377687817590780421459576405332538965451686493927783126856390625) (198483492200721890208133764376413745722492643469104510118821578954721) := rfl
  have hBridge3 : q11EdgeS004G022082P02LogY = N3.frac (-33357370065) (241520536879) := rfl
  have hInt4 : (241520536879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (241520536879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58332169734320399060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-33357370065 : Int) * (-33357370065 : Int) * (58332169734320399060641 : Int) = (1112714137653358104225 : Int) * 241520536879 * 241520536879 := rfl
  have hBridge8 : (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogY) = N3.frac (1112714137653358104225) (58332169734320399060641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P02LogY ^ 2) = (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogY) := pow_two q11EdgeS004G022082P02LogY
  have hBridge10 : (q11EdgeS004G022082P02LogY ^ 2) = N3.frac (1112714137653358104225) (58332169734320399060641) := hBridge9.trans hBridge8
  have hInt11 : (198483492200721890208133764376413745722492643469104510118821578954721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (58332169734320399060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11577972756513168421404027874426101275779035533671997744068554860196194585805187023072236161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1377687817590780421459576405332538965451686493927783126856390625 : Int) * (1112714137653358104225 : Int) * (11577972756513168421404027874426101275779035533671997744068554860196194585805187023072236161 : Int) = (1532972711906062156535878743248233640621053991458865600824863575051599687576062890625 : Int) * 198483492200721890208133764376413745722492643469104510118821578954721 * 58332169734320399060641 := rfl
  have hBridge15 : (q11EdgeS004G022082P02LogP3 * (q11EdgeS004G022082P02LogY ^ 2)) = N3.frac (1532972711906062156535878743248233640621053991458865600824863575051599687576062890625) (11577972756513168421404027874426101275779035533671997744068554860196194585805187023072236161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11577972756513168421404027874426101275779035533671997744068554860196194585805187023072236161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11577972756513168421404027874426101275779035533671997744068554860196194585805187023072236161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1532972711906062156535878743248233640621053991458865600824863575051599687576062890625 : Int) * 11577972756513168421404027874426101275779035533671997744068554860196194585805187023072236161 = (1532972711906062156535878743248233640621053991458865600824863575051599687576062890625 : Int) * 11577972756513168421404027874426101275779035533671997744068554860196194585805187023072236161 := rfl
  have hBridge19 : (q11EdgeS004G022082P02LogP3 * (q11EdgeS004G022082P02LogY ^ 2)) = q11EdgeS004G022082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P02LogY ^ 2) 3 q11EdgeS004G022082P02LogP3 q11EdgeS004G022082P02LogP4 q11EdgeS004G022082P02LogP3_exact hBridge19
theorem q11EdgeS004G022082P02LogP5_exact : (q11EdgeS004G022082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G022082P02LogP5 := by
  have hBridge1 : q11EdgeS004G022082P02LogP5 = N3.frac (1705760409174683722457781082209399801081165686152598795501758332080273938470637619627821001333123525390625) (675368272012263565958782501139055052827916546584703779360341502039660499226793232313718685881202218833871712039201) := rfl
  have hBridge2 : q11EdgeS004G022082P02LogP4 = N3.frac (1532972711906062156535878743248233640621053991458865600824863575051599687576062890625) (11577972756513168421404027874426101275779035533671997744068554860196194585805187023072236161) := rfl
  have hBridge3 : q11EdgeS004G022082P02LogY = N3.frac (-33357370065) (241520536879) := rfl
  have hInt4 : (241520536879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (241520536879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58332169734320399060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-33357370065 : Int) * (-33357370065 : Int) * (58332169734320399060641 : Int) = (1112714137653358104225 : Int) * 241520536879 * 241520536879 := rfl
  have hBridge8 : (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogY) = N3.frac (1112714137653358104225) (58332169734320399060641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P02LogY ^ 2) = (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogY) := pow_two q11EdgeS004G022082P02LogY
  have hBridge10 : (q11EdgeS004G022082P02LogY ^ 2) = N3.frac (1112714137653358104225) (58332169734320399060641) := hBridge9.trans hBridge8
  have hInt11 : (11577972756513168421404027874426101275779035533671997744068554860196194585805187023072236161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (58332169734320399060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (675368272012263565958782501139055052827916546584703779360341502039660499226793232313718685881202218833871712039201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1532972711906062156535878743248233640621053991458865600824863575051599687576062890625 : Int) * (1112714137653358104225 : Int) * (675368272012263565958782501139055052827916546584703779360341502039660499226793232313718685881202218833871712039201 : Int) = (1705760409174683722457781082209399801081165686152598795501758332080273938470637619627821001333123525390625 : Int) * 11577972756513168421404027874426101275779035533671997744068554860196194585805187023072236161 * 58332169734320399060641 := rfl
  have hBridge15 : (q11EdgeS004G022082P02LogP4 * (q11EdgeS004G022082P02LogY ^ 2)) = N3.frac (1705760409174683722457781082209399801081165686152598795501758332080273938470637619627821001333123525390625) (675368272012263565958782501139055052827916546584703779360341502039660499226793232313718685881202218833871712039201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (675368272012263565958782501139055052827916546584703779360341502039660499226793232313718685881202218833871712039201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (675368272012263565958782501139055052827916546584703779360341502039660499226793232313718685881202218833871712039201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1705760409174683722457781082209399801081165686152598795501758332080273938470637619627821001333123525390625 : Int) * 675368272012263565958782501139055052827916546584703779360341502039660499226793232313718685881202218833871712039201 = (1705760409174683722457781082209399801081165686152598795501758332080273938470637619627821001333123525390625 : Int) * 675368272012263565958782501139055052827916546584703779360341502039660499226793232313718685881202218833871712039201 := rfl
  have hBridge19 : (q11EdgeS004G022082P02LogP4 * (q11EdgeS004G022082P02LogY ^ 2)) = q11EdgeS004G022082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P02LogY ^ 2) 4 q11EdgeS004G022082P02LogP4 q11EdgeS004G022082P02LogP5 q11EdgeS004G022082P02LogP4_exact hBridge19
theorem q11EdgeS004G022082P02LogP6_exact : (q11EdgeS004G022082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G022082P02LogP6 := by
  have hBridge1 : q11EdgeS004G022082P02LogP6 = N3.frac (1898023722738047467682989049594540258420403271930784337101761787549308711671012419721755197675862172568077669012592402587890625) (39395696676194027418991269921797710535817346440410507957905606252828279381734952797325149580001768742968682395285981408712996450968187841) := rfl
  have hBridge2 : q11EdgeS004G022082P02LogP5 = N3.frac (1705760409174683722457781082209399801081165686152598795501758332080273938470637619627821001333123525390625) (675368272012263565958782501139055052827916546584703779360341502039660499226793232313718685881202218833871712039201) := rfl
  have hBridge3 : q11EdgeS004G022082P02LogY = N3.frac (-33357370065) (241520536879) := rfl
  have hInt4 : (241520536879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (241520536879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58332169734320399060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-33357370065 : Int) * (-33357370065 : Int) * (58332169734320399060641 : Int) = (1112714137653358104225 : Int) * 241520536879 * 241520536879 := rfl
  have hBridge8 : (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogY) = N3.frac (1112714137653358104225) (58332169734320399060641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P02LogY ^ 2) = (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogY) := pow_two q11EdgeS004G022082P02LogY
  have hBridge10 : (q11EdgeS004G022082P02LogY ^ 2) = N3.frac (1112714137653358104225) (58332169734320399060641) := hBridge9.trans hBridge8
  have hInt11 : (675368272012263565958782501139055052827916546584703779360341502039660499226793232313718685881202218833871712039201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (58332169734320399060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39395696676194027418991269921797710535817346440410507957905606252828279381734952797325149580001768742968682395285981408712996450968187841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1705760409174683722457781082209399801081165686152598795501758332080273938470637619627821001333123525390625 : Int) * (1112714137653358104225 : Int) * (39395696676194027418991269921797710535817346440410507957905606252828279381734952797325149580001768742968682395285981408712996450968187841 : Int) = (1898023722738047467682989049594540258420403271930784337101761787549308711671012419721755197675862172568077669012592402587890625 : Int) * 675368272012263565958782501139055052827916546584703779360341502039660499226793232313718685881202218833871712039201 * 58332169734320399060641 := rfl
  have hBridge15 : (q11EdgeS004G022082P02LogP5 * (q11EdgeS004G022082P02LogY ^ 2)) = N3.frac (1898023722738047467682989049594540258420403271930784337101761787549308711671012419721755197675862172568077669012592402587890625) (39395696676194027418991269921797710535817346440410507957905606252828279381734952797325149580001768742968682395285981408712996450968187841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39395696676194027418991269921797710535817346440410507957905606252828279381734952797325149580001768742968682395285981408712996450968187841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39395696676194027418991269921797710535817346440410507957905606252828279381734952797325149580001768742968682395285981408712996450968187841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1898023722738047467682989049594540258420403271930784337101761787549308711671012419721755197675862172568077669012592402587890625 : Int) * 39395696676194027418991269921797710535817346440410507957905606252828279381734952797325149580001768742968682395285981408712996450968187841 = (1898023722738047467682989049594540258420403271930784337101761787549308711671012419721755197675862172568077669012592402587890625 : Int) * 39395696676194027418991269921797710535817346440410507957905606252828279381734952797325149580001768742968682395285981408712996450968187841 := rfl
  have hBridge19 : (q11EdgeS004G022082P02LogP5 * (q11EdgeS004G022082P02LogY ^ 2)) = q11EdgeS004G022082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P02LogY ^ 2) 5 q11EdgeS004G022082P02LogP5 q11EdgeS004G022082P02LogP6 q11EdgeS004G022082P02LogP5_exact hBridge19
def q11EdgeS004G022082P02LogPositive : QI := ⟨((304644315857 : Rat) / 274877906944), ((304644315865 : Rat) / 274877906944)⟩
theorem q11EdgeS004G022082P02LogPositive_exact : logPos q11EdgeS004G022082P02LogArgument q11EdgeS004G022082P02LogK = q11EdgeS004G022082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G022082P02LogArgument q11EdgeS004G022082P02LogK q11EdgeS004G022082P02LogDown q11EdgeS004G022082P02LogUp q11EdgeS004G022082P02LogY q11EdgeS004G022082P02LogH0 q11EdgeS004G022082P02LogP6 q11EdgeS004G022082P02LogPositive
    q11EdgeS004G022082P02LogDown_exact q11EdgeS004G022082P02LogUp_exact q11EdgeS004G022082P02LogY_exact q11EdgeS004G022082P02LogH0_exact q11EdgeS004G022082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P02LogDown = N3.frac (104081583407) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G022082P02LogUp = N3.frac (832652667257) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G022082P02LogY = N3.frac (-33357370065) (241520536879) := rfl
  have hBridge7 : q11EdgeS004G022082P02LogH0 = N3.frac (52337856819353980394635244917982410477058621062580706699210705243523285133734284104995296843519467405303430792308252) (52003356944944294578826252587707239067749574087022191010746295657053858440463078888156338812852570850208121827018477) := rfl
  have hBridge8 : q11EdgeS004G022082P02LogP6 = N3.frac (1898023722738047467682989049594540258420403271930784337101761787549308711671012419721755197675862172568077669012592402587890625) (39395696676194027418991269921797710535817346440410507957905606252828279381734952797325149580001768742968682395285981408712996450968187841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (104081583407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104081583406 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G022082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (241520536879 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 241520536878 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-33357370065 : Int) * 1 < (0 : Int) * 241520536879 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33357370064 rfl
  have hBridge16 : q11EdgeS004G022082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G022082P02LogY) = N3.frac (33357370065) (241520536879) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-33357370065) (241520536879))
  have hInt18 : (241520536879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52003356944944294578826252587707239067749574087022191010746295657053858440463078888156338812852570850208121827018477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12559878688853219271426045710642715415317680587821185839302332985552113953959108470444849344567178417217651072547740932892913283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-33357370065 : Int) * (52337856819353980394635244917982410477058621062580706699210705243523285133734284104995296843519467405303430792308252 : Int) * (12559878688853219271426045710642715415317680587821185839302332985552113953959108470444849344567178417217651072547740932892913283 : Int) = (-1745853258332174578254602605421049839443977615483108157294796138217842166650487530268175431893805271270411884553142517517276380 : Int) * 241520536879 * 52003356944944294578826252587707239067749574087022191010746295657053858440463078888156338812852570850208121827018477 := rfl
  have hBridge22 : (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogH0) = N3.frac (-1745853258332174578254602605421049839443977615483108157294796138217842166650487530268175431893805271270411884553142517517276380) (12559878688853219271426045710642715415317680587821185839302332985552113953959108470444849344567178417217651072547740932892913283) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12559878688853219271426045710642715415317680587821185839302332985552113953959108470444849344567178417217651072547740932892913283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12559878688853219271426045710642715415317680587821185839302332985552113953959108470444849344567178417217651072547740932892913283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1745853258332174578254602605421049839443977615483108157294796138217842166650487530268175431893805271270411884553142517517276380 : Int) * (12559878688853219271426045710642715415317680587821185839302332985552113953959108470444849344567178417217651072547740932892913283 : Int) = (-3491706516664349156509205210842099678887955230966216314589592276435684333300975060536350863787610542540823769106285035034552760 : Int) * 1 * 12559878688853219271426045710642715415317680587821185839302332985552113953959108470444849344567178417217651072547740932892913283 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogH0)) = N3.frac (-3491706516664349156509205210842099678887955230966216314589592276435684333300975060536350863787610542540823769106285035034552760) (12559878688853219271426045710642715415317680587821185839302332985552113953959108470444849344567178417217651072547740932892913283) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (241520536879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (39395696676194027418991269921797710535817346440410507957905606252828279381734952797325149580001768742968682395285981408712996450968187841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9514869811956617320608018192126587393443640271369085463146463954587065448470431986089693001691008548571397128392705928574775631262658326708039888239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33357370065 : Int) * (1898023722738047467682989049594540258420403271930784337101761787549308711671012419721755197675862172568077669012592402587890625 : Int) * (9514869811956617320608018192126587393443640271369085463146463954587065448470431986089693001691008548571397128392705928574775631262658326708039888239 : Int) = (63313079711522004435037593832667717603670124288332000198409177510758200130138345817869692460210962408288258210915627918131731265869140625 : Int) * 241520536879 * 39395696676194027418991269921797710535817346440410507957905606252828279381734952797325149580001768742968682395285981408712996450968187841 := rfl
  have hBridge32 : ((-q11EdgeS004G022082P02LogY) * q11EdgeS004G022082P02LogP6) = N3.frac (63313079711522004435037593832667717603670124288332000198409177510758200130138345817869692460210962408288258210915627918131731265869140625) (9514869811956617320608018192126587393443640271369085463146463954587065448470431986089693001691008548571397128392705928574775631262658326708039888239) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (241520536879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (241520536879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (58332169734320399060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-33357370065 : Int) * (-33357370065 : Int) * (58332169734320399060641 : Int) = (1112714137653358104225 : Int) * 241520536879 * 241520536879 := rfl
  have hBridge37 : (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogY) = N3.frac (1112714137653358104225) (58332169734320399060641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G022082P02LogY ^ 2) = (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogY) := pow_two q11EdgeS004G022082P02LogY
  have hBridge39 : (q11EdgeS004G022082P02LogY ^ 2) = N3.frac (1112714137653358104225) (58332169734320399060641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (58332169734320399060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (58332169734320399060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 58332169734320399060641 - (1112714137653358104225 : Int) * 1) * (58332169734320399060641 : Int) = (57219455596667040956416 : Int) * 1 * 58332169734320399060641 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G022082P02LogY ^ 2)) = N3.frac (57219455596667040956416) (58332169734320399060641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (9514869811956617320608018192126587393443640271369085463146463954587065448470431986089693001691008548571397128392705928574775631262658326708039888239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (58332169734320399060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (9333369103069629009819424436351165085177594466353796543322063308699231140381272497740597903146124525438650244650007947439569879654469644389621694464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (57219455596667040956416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (63313079711522004435037593832667717603670124288332000198409177510758200130138345817869692460210962408288258210915627918131731265869140625 : Int) * 58332169734320399060641 * (9333369103069629009819424436351165085177594466353796543322063308699231140381272497740597903146124525438650244650007947439569879654469644389621694464 : Int) = (63313079711522004435037593832667717603670124288332000198409177510758200130138345817869692460210962408288258210915627918131731265869140625 : Int) * 9514869811956617320608018192126587393443640271369085463146463954587065448470431986089693001691008548571397128392705928574775631262658326708039888239 * (57219455596667040956416 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G022082P02LogY) * q11EdgeS004G022082P02LogP6) / ((1 : Rat) - (q11EdgeS004G022082P02LogY ^ 2))) = N3.frac (63313079711522004435037593832667717603670124288332000198409177510758200130138345817869692460210962408288258210915627918131731265869140625) (9333369103069629009819424436351165085177594466353796543322063308699231140381272497740597903146124525438650244650007947439569879654469644389621694464) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (9333369103069629009819424436351165085177594466353796543322063308699231140381272497740597903146124525438650244650007947439569879654469644389621694464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4666684551534814504909712218175582542588797233176898271661031654349615570190636248870298951573062262719325122325003973719784939827234822194810847232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (63313079711522004435037593832667717603670124288332000198409177510758200130138345817869692460210962408288258210915627918131731265869140625 : Int) * (4666684551534814504909712218175582542588797233176898271661031654349615570190636248870298951573062262719325122325003973719784939827234822194810847232 : Int) = (63313079711522004435037593832667717603670124288332000198409177510758200130138345817869692460210962408288258210915627918131731265869140625 : Int) * 1 * 9333369103069629009819424436351165085177594466353796543322063308699231140381272497740597903146124525438650244650007947439569879654469644389621694464 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G022082P02LogY) * q11EdgeS004G022082P02LogP6) / ((1 : Rat) - (q11EdgeS004G022082P02LogY ^ 2)))) = N3.frac (63313079711522004435037593832667717603670124288332000198409177510758200130138345817869692460210962408288258210915627918131731265869140625) (4666684551534814504909712218175582542588797233176898271661031654349615570190636248870298951573062262719325122325003973719784939827234822194810847232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G022082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G022082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G022082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G022082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((832652667257 : Int) * 137438953472 - (104081583407 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS004G022082P02LogUp - q11EdgeS004G022082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (832652667256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (104081583407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (832652667256 : Int) = (1 : Int) * 1099511627776 * (104081583407 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G022082P02LogUp - q11EdgeS004G022082P02LogDown) / q11EdgeS004G022082P02LogDown) = N3.frac (1) (832652667256) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (12559878688853219271426045710642715415317680587821185839302332985552113953959108470444849344567178417217651072547740932892913283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4666684551534814504909712218175582542588797233176898271661031654349615570190636248870298951573062262719325122325003973719784939827234822194810847232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (359334710468180716878047840799519855779337386954621166917899437384920398904678991163013019271125794229388034419025305976423440366697081309000435236864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3491706516664349156509205210842099678887955230966216314589592276435684333300975060536350863787610542540823769106285035034552760 : Int) * 4666684551534814504909712218175582542588797233176898271661031654349615570190636248870298951573062262719325122325003973719784939827234822194810847232 - (63313079711522004435037593832667717603670124288332000198409177510758200130138345817869692460210962408288258210915627918131731265869140625 : Int) * 12559878688853219271426045710642715415317680587821185839302332985552113953959108470444849344567178417217651072547740932892913283) * (359334710468180716878047840799519855779337386954621166917899437384920398904678991163013019271125794229388034419025305976423440366697081309000435236864 : Int) = (-99896772998309443063546338956717596454757083305517782934879682683039897281218957468550497586544444715422029180551290336414532499628843857790530082205 : Int) * 12559878688853219271426045710642715415317680587821185839302332985552113953959108470444849344567178417217651072547740932892913283 * 4666684551534814504909712218175582542588797233176898271661031654349615570190636248870298951573062262719325122325003973719784939827234822194810847232 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082P02LogY) * q11EdgeS004G022082P02LogP6) / ((1 : Rat) - (q11EdgeS004G022082P02LogY ^ 2))))) = N3.frac (-99896772998309443063546338956717596454757083305517782934879682683039897281218957468550497586544444715422029180551290336414532499628843857790530082205) (359334710468180716878047840799519855779337386954621166917899437384920398904678991163013019271125794229388034419025305976423440366697081309000435236864) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G022082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (359334710468180716878047840799519855779337386954621166917899437384920398904678991163013019271125794229388034419025305976423440366697081309000435236864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (171344142183390005530380173110732963456791585423765738924932211582622718288745399075991162906229874720281617364418652523242683585499325422764032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-99896772998309443063546338956717596454757083305517782934879682683039897281218957468550497586544444715422029180551290336414532499628843857790530082205 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 359334710468180716878047840799519855779337386954621166917899437384920398904678991163013019271125794229388034419025305976423440366697081309000435236864) * (171344142183390005530380173110732963456791585423765738924932211582622718288745399075991162906229874720281617364418652523242683585499325422764032000000000000000000000 : Int) = (189898924769581802120206504556912143355838558857728812373688749173436169707139323129852000630976687526149264580458869958216055596143101232348385236722440470899088063 : Int) * 359334710468180716878047840799519855779337386954621166917899437384920398904678991163013019271125794229388034419025305976423440366697081309000435236864 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082P02LogY) * q11EdgeS004G022082P02LogP6) / ((1 : Rat) - (q11EdgeS004G022082P02LogY ^ 2))))) + ((q11EdgeS004G022082P02LogK : Rat) * L2.lo)) = N3.frac (189898924769581802120206504556912143355838558857728812373688749173436169707139323129852000630976687526149264580458869958216055596143101232348385236722440470899088063) (171344142183390005530380173110732963456791585423765738924932211582622718288745399075991162906229874720281617364418652523242683585499325422764032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (12559878688853219271426045710642715415317680587821185839302332985552113953959108470444849344567178417217651072547740932892913283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4666684551534814504909712218175582542588797233176898271661031654349615570190636248870298951573062262719325122325003973719784939827234822194810847232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (359334710468180716878047840799519855779337386954621166917899437384920398904678991163013019271125794229388034419025305976423440366697081309000435236864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3491706516664349156509205210842099678887955230966216314589592276435684333300975060536350863787610542540823769106285035034552760 : Int) * 4666684551534814504909712218175582542588797233176898271661031654349615570190636248870298951573062262719325122325003973719784939827234822194810847232 + (63313079711522004435037593832667717603670124288332000198409177510758200130138345817869692460210962408288258210915627918131731265869140625 : Int) * 12559878688853219271426045710642715415317680587821185839302332985552113953959108470444849344567178417217651072547740932892913283) * (359334710468180716878047840799519855779337386954621166917899437384920398904678991163013019271125794229388034419025305976423440366697081309000435236864 : Int) = (-99896772988559228787971950273721807004526254794552583794476554652484883944562194648509192330592512076549540969674898571933525800236557242846682425955 : Int) * 12559878688853219271426045710642715415317680587821185839302332985552113953959108470444849344567178417217651072547740932892913283 * 4666684551534814504909712218175582542588797233176898271661031654349615570190636248870298951573062262719325122325003973719784939827234822194810847232 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082P02LogY) * q11EdgeS004G022082P02LogP6) / ((1 : Rat) - (q11EdgeS004G022082P02LogY ^ 2))))) = N3.frac (-99896772988559228787971950273721807004526254794552583794476554652484883944562194648509192330592512076549540969674898571933525800236557242846682425955) (359334710468180716878047840799519855779337386954621166917899437384920398904678991163013019271125794229388034419025305976423440366697081309000435236864) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (359334710468180716878047840799519855779337386954621166917899437384920398904678991163013019271125794229388034419025305976423440366697081309000435236864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (832652667256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (359334710468180716878047840799519855779337386954621166917899437384920398904678991163013019271125794229388034419025305976423440366697081309000435236864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-99896772988559228787971950273721807004526254794552583794476554652484883944562194648509192330592512076549540969674898571933525800236557242846682425955 : Int) * 832652667256 + (1 : Int) * 359334710468180716878047840799519855779337386954621166917899437384920398904678991163013019271125794229388034419025305976423440366697081309000435236864) * (359334710468180716878047840799519855779337386954621166917899437384920398904678991163013019271125794229388034419025305976423440366697081309000435236864 : Int) = (-99896772988127674642289134781601072495647762459757187829874426259878949291526607689021835365777494392497036437059323734569270834592912497081490483811 : Int) * 359334710468180716878047840799519855779337386954621166917899437384920398904678991163013019271125794229388034419025305976423440366697081309000435236864 * 832652667256 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082P02LogY) * q11EdgeS004G022082P02LogP6) / ((1 : Rat) - (q11EdgeS004G022082P02LogY ^ 2))))) + ((q11EdgeS004G022082P02LogUp - q11EdgeS004G022082P02LogDown) / q11EdgeS004G022082P02LogDown)) = N3.frac (-99896772988127674642289134781601072495647762459757187829874426259878949291526607689021835365777494392497036437059323734569270834592912497081490483811) (359334710468180716878047840799519855779337386954621166917899437384920398904678991163013019271125794229388034419025305976423440366697081309000435236864) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G022082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (359334710468180716878047840799519855779337386954621166917899437384920398904678991163013019271125794229388034419025305976423440366697081309000435236864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (171344142183390005530380173110732963456791585423765738924932211582622718288745399075991162906229874720281617364418652523242683585499325422764032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-99896772988127674642289134781601072495647762459757187829874426259878949291526607689021835365777494392497036437059323734569270834592912497081490483811 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 359334710468180716878047840799519855779337386954621166917899437384920398904678991163013019271125794229388034419025305976423440366697081309000435236864) * (171344142183390005530380173110732963456791585423765738924932211582622718288745399075991162906229874720281617364418652523242683585499325422764032000000000000000000000 : Int) = (189898924774436847640023796577735090568470459896546997615656871272869205711934468476635878489413419010205269477592801208933236674993838791028865468545119114420397377 : Int) * 359334710468180716878047840799519855779337386954621166917899437384920398904678991163013019271125794229388034419025305976423440366697081309000435236864 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082P02LogY) * q11EdgeS004G022082P02LogP6) / ((1 : Rat) - (q11EdgeS004G022082P02LogY ^ 2))))) + ((q11EdgeS004G022082P02LogUp - q11EdgeS004G022082P02LogDown) / q11EdgeS004G022082P02LogDown)) + ((q11EdgeS004G022082P02LogK : Rat) * L2.hi)) = N3.frac (189898924774436847640023796577735090568470459896546997615656871272869205711934468476635878489413419010205269477592801208933236674993838791028865468545119114420397377) (171344142183390005530380173110732963456791585423765738924932211582622718288745399075991162906229874720281617364418652523242683585499325422764032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (171344142183390005530380173110732963456791585423765738924932211582622718288745399075991162906229874720281617364418652523242683585499325422764032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1218577263428 : Int) * 171344142183390005530380173110732963456791585423765738924932211582622718288745399075991162906229874720281617364418652523242683585499325422764032000000000000000000000 ≤ (189898924769581802120206504556912143355838558857728812373688749173436169707139323129852000630976687526149264580458869958216055596143101232348385236722440470899088063 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61523124719324780887747748949299756497441837681613886501900522649402845475349120750412681244842206578546418883343865272752266800301348406395917265516274383100837888 rfl
  have hInt115 : (189898924769581802120206504556912143355838558857728812373688749173436169707139323129852000630976687526149264580458869958216055596143101232348385236722440470899088063 : Int) * 1099511627776 < ((1218577263428 : Int)+1) * 171344142183390005530380173110732963456791585423765738924932211582622718288745399075991162906229874720281617364418652523242683585499325422764032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109821017464065224642632424161433206959349747742151852423031688933219872813396278325578481661387668141735198481074787250490416785197977016368114734483725616899162111 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082P02LogY) * q11EdgeS004G022082P02LogP6) / ((1 : Rat) - (q11EdgeS004G022082P02LogY ^ 2))))) + ((q11EdgeS004G022082P02LogK : Rat) * L2.lo))) = N3.frac (1218577263428) 1099511627776 := root129_rdn_cert (1218577263428 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (171344142183390005530380173110732963456791585423765738924932211582622718288745399075991162906229874720281617364418652523242683585499325422764032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1218577263460 : Int)-1) * 171344142183390005530380173110732963456791585423765738924932211582622718288745399075991162906229874720281617364418652523242683585499325422764032000000000000000000000 < (189898924774436847640023796577735090568470459896546997615656871272869205711934468476635878489413419010205269477592801208933236674993838791028865468545119114420397377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88033719455121425373337559371201389633230908251546339278537907930024580189095299998022159895162225444972467144488972469551336132777398669454155996182714762030743551 rfl
  have hInt119 : (189898924774436847640023796577735090568470459896546997615656871272869205711934468476635878489413419010205269477592801208933236674993838791028865468545119114420397377 : Int) * 1099511627776 ≤ (1218577263460 : Int) * 171344142183390005530380173110732963456791585423765738924932211582622718288745399075991162906229874720281617364418652523242683585499325422764032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83310422728268580157042613739531573823560677172219399646394303652598138099650099077969003011067649275309150219929680053691347452721926753309876003817285237969256448 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082P02LogY) * q11EdgeS004G022082P02LogP6) / ((1 : Rat) - (q11EdgeS004G022082P02LogY ^ 2))))) + ((q11EdgeS004G022082P02LogUp - q11EdgeS004G022082P02LogDown) / q11EdgeS004G022082P02LogDown)) + ((q11EdgeS004G022082P02LogK : Rat) * L2.hi))) = N3.frac (1218577263460) 1099511627776 := root129_rup_cert (1218577263460 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G022082P02LogPositive.lo = N3.frac (304644315857) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G022082P02LogPositive.hi = N3.frac (304644315865) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1218577263428 : Int) * 274877906944 = (304644315857 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082P02LogY) * q11EdgeS004G022082P02LogP6) / ((1 : Rat) - (q11EdgeS004G022082P02LogY ^ 2))))) + ((q11EdgeS004G022082P02LogK : Rat) * L2.lo))) = q11EdgeS004G022082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1218577263460 : Int) * 274877906944 = (304644315865 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G022082P02LogY * q11EdgeS004G022082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082P02LogY) * q11EdgeS004G022082P02LogP6) / ((1 : Rat) - (q11EdgeS004G022082P02LogY ^ 2))))) + ((q11EdgeS004G022082P02LogUp - q11EdgeS004G022082P02LogDown) / q11EdgeS004G022082P02LogDown)) + ((q11EdgeS004G022082P02LogK : Rat) * L2.hi))) = q11EdgeS004G022082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G022082P02LogValue : QI := ⟨((304644315857 : Rat) / 274877906944), ((304644315865 : Rat) / 274877906944)⟩
theorem q11EdgeS004G022082P02LogValue_exact : logI q11EdgeS004G022082P02LogArgument = q11EdgeS004G022082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G022082P02LogArgument q11EdgeS004G022082P02LogK q11EdgeS004G022082P02LogPositive q11EdgeS004G022082P02LogValue q11EdgeS004G022082P02LogK_exact q11EdgeS004G022082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P02LogArgument = N3.frac (102391966002547941572920056801663323356236361) (33801956577382884354898591649445684025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (33801956577382884354898591649445684025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33801956577382884354898591649445684024999999 rfl
  have hInt7 : (0 : Int) * 33801956577382884354898591649445684025000000 < (102391966002547941572920056801663323356236361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102391966002547941572920056801663323356236360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G022082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G022082P02LogPositive.lo = N3.frac (304644315857) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G022082P02LogPositive.hi = N3.frac (304644315865) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G022082P02LogValue.lo = N3.frac (304644315857) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G022082P02LogValue.hi = N3.frac (304644315865) (274877906944) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (304644315857 : Int) * 274877906944 = (304644315857 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G022082P02LogPositive.lo = q11EdgeS004G022082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (304644315865 : Int) * 274877906944 = (304644315865 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G022082P02LogPositive.hi = q11EdgeS004G022082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G022082P02AtanMagnitude : Rat := ((9002772954605417978269 : Rat) / 4619745136950000000000)
def q11EdgeS004G022082P02AtanReduced : Rat := ((4619745136950000000000 : Rat) / 9002772954605417978269)
def q11EdgeS004G022082P02AtanRatio : Rat := ((236717319294582021731 : Rat) / 22625291046160835956538)
def q11EdgeS004G022082P02AtanDown : Rat := ((5751825347 : Rat) / 549755813888)
def q11EdgeS004G022082P02AtanUp : Rat := ((11503650695 : Rat) / 1099511627776)
def q11EdgeS004G022082P02AtanIndex : Nat := 2
theorem q11EdgeS004G022082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G022082P02AtanArgument = q11EdgeS004G022082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G022082P02AtanArgument = N3.frac (9002772954605417978269) (4619745136950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4619745136950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619745136949999999999 rfl
  have hInt5 : (0 : Int) * 4619745136950000000000 ≤ (9002772954605417978269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9002772954605417978269 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G022082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G022082P02AtanMagnitude = N3.frac (9002772954605417978269) (4619745136950000000000) := rfl
  have hInt8 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9002772954605417978269 : Int) * 4619745136950000000000 = (9002772954605417978269 : Int) * 4619745136950000000000 := rfl
  have hBridge11 : q11EdgeS004G022082P02AtanArgument = q11EdgeS004G022082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G022082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G022082P02AtanMagnitude = q11EdgeS004G022082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G022082P02AtanMagnitude = N3.frac (9002772954605417978269) (4619745136950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4619745136950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619745136949999999999 rfl
  have hInt5 : (1 : Int) * 4619745136950000000000 < (9002772954605417978269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4383027817655417978268 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G022082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9002772954605417978269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9002772954605417978269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4619745136950000000000 * (9002772954605417978269 : Int) = (4619745136950000000000 : Int) * 1 * (9002772954605417978269 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G022082P02AtanMagnitude) = N3.frac (4619745136950000000000) (9002772954605417978269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G022082P02AtanReduced = N3.frac (4619745136950000000000) (9002772954605417978269) := rfl
  have hInt14 : (9002772954605417978269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9002772954605417978269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4619745136950000000000 : Int) * 9002772954605417978269 = (4619745136950000000000 : Int) * 9002772954605417978269 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G022082P02AtanMagnitude) = q11EdgeS004G022082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G022082P02AtanIndex_exact : atIdx q11EdgeS004G022082P02AtanReduced = q11EdgeS004G022082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G022082P02AtanReduced = N3.frac (4619745136950000000000) (9002772954605417978269) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (9002772954605417978269 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9002772954605417978268 rfl
  have hInt12 : (1 : Int) * 9002772954605417978269 ≤ (4619745136950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27955188140994582021731 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G022082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (9002772954605417978269 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9002772954605417978268 rfl
  have hInt24 : (3 : Int) * 9002772954605417978269 ≤ (4619745136950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9949642231783746065193 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G022082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (9002772954605417978269 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9002772954605417978268 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (4619745136950000000000 : Int) * 8 < (5 : Int) * 9002772954605417978269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8055903677427089891344 rfl
  have hBridge37 : q11EdgeS004G022082P02AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G022082P02AtanIndex]
theorem q11EdgeS004G022082P02AtanRatio_exact : (q11EdgeS004G022082P02AtanReduced - (q11EdgeS004G022082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G022082P02AtanReduced * ((q11EdgeS004G022082P02AtanIndex : Rat) / 4)) = q11EdgeS004G022082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G022082P02AtanReduced = N3.frac (4619745136950000000000) (9002772954605417978269) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G022082P02AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G022082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G022082P02AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G022082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9002772954605417978269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18005545909210835956538 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4619745136950000000000 : Int) * 2 - (1 : Int) * 9002772954605417978269) * (18005545909210835956538 : Int) = (236717319294582021731 : Int) * 9002772954605417978269 * 2 := rfl
  have hBridge16 : (q11EdgeS004G022082P02AtanReduced - ((q11EdgeS004G022082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (236717319294582021731) (18005545909210835956538) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9002772954605417978269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9002772954605417978269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4619745136950000000000 : Int) * (1 : Int) * (9002772954605417978269 : Int) = (2309872568475000000000 : Int) * 9002772954605417978269 * 2 := rfl
  have hBridge22 : (q11EdgeS004G022082P02AtanReduced * ((q11EdgeS004G022082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (2309872568475000000000) (9002772954605417978269) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9002772954605417978269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9002772954605417978269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 9002772954605417978269 + (2309872568475000000000 : Int) * 1) * (9002772954605417978269 : Int) = (11312645523080417978269 : Int) * 1 * 9002772954605417978269 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G022082P02AtanReduced * ((q11EdgeS004G022082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11312645523080417978269) (9002772954605417978269) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (18005545909210835956538 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9002772954605417978269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22625291046160835956538 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11312645523080417978269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (236717319294582021731 : Int) * 9002772954605417978269 * (22625291046160835956538 : Int) = (236717319294582021731 : Int) * 18005545909210835956538 * (11312645523080417978269 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G022082P02AtanReduced - ((q11EdgeS004G022082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G022082P02AtanReduced * ((q11EdgeS004G022082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (236717319294582021731) (22625291046160835956538) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G022082P02AtanRatio = N3.frac (236717319294582021731) (22625291046160835956538) := rfl
  have hInt35 : (22625291046160835956538 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (22625291046160835956538 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (236717319294582021731 : Int) * 22625291046160835956538 = (236717319294582021731 : Int) * 22625291046160835956538 := rfl
  have hBridge38 : ((q11EdgeS004G022082P02AtanReduced - ((q11EdgeS004G022082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G022082P02AtanReduced * ((q11EdgeS004G022082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G022082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G022082P02AtanDown_exact : rdn q11EdgeS004G022082P02AtanRatio = q11EdgeS004G022082P02AtanDown := by
  have hBridge1 : q11EdgeS004G022082P02AtanRatio = N3.frac (236717319294582021731) (22625291046160835956538) := rfl
  have hInt2 : 0 < (22625291046160835956538 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (11503650694 : Int) * 22625291046160835956538 ≤ (236717319294582021731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15236924183948297662884 rfl
  have hInt4 : (236717319294582021731 : Int) * 1099511627776 < ((11503650694 : Int)+1) * 22625291046160835956538 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7388366862212538293653 rfl
  have hBridge5 : (rdn q11EdgeS004G022082P02AtanRatio) = N3.frac (11503650694) 1099511627776 := root129_rdn_cert (11503650694 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G022082P02AtanDown = N3.frac (5751825347) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11503650694 : Int) * 549755813888 = (5751825347 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G022082P02AtanRatio) = q11EdgeS004G022082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G022082P02AtanUp_exact : rup q11EdgeS004G022082P02AtanRatio = q11EdgeS004G022082P02AtanUp := by
  have hBridge1 : q11EdgeS004G022082P02AtanRatio = N3.frac (236717319294582021731) (22625291046160835956538) := rfl
  have hInt2 : 0 < (22625291046160835956538 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((11503650695 : Int)-1) * 22625291046160835956538 < (236717319294582021731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15236924183948297662883 rfl
  have hInt4 : (236717319294582021731 : Int) * 1099511627776 ≤ (11503650695 : Int) * 22625291046160835956538 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7388366862212538293654 rfl
  have hBridge5 : (rup q11EdgeS004G022082P02AtanRatio) = N3.frac (11503650695) 1099511627776 := root129_rup_cert (11503650695 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G022082P02AtanUp = N3.frac (11503650695) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11503650695 : Int) * 1099511627776 = (11503650695 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G022082P02AtanRatio) = q11EdgeS004G022082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G022082P02AtanH0 : Rat := ((8737470090312321036913334361144864093826026286181248795368793709233073230430204074269734851671437882479044387703687684237 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G022082P02AtanH1 : Rat := ((9636339867664145790296895530542640056300172015299395143805869352740612898945275654221281835800347 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G022082P02AtanH2 : Rat := ((19130145123585601491083719445278576099955339049921685178467987283628480637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G022082P02AtanH3 : Rat := ((9042271536736015358494901183181863913185246568175 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G022082P02AtanH4 : Rat := ((3324248252486828705408303 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G022082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G022082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G022082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G022082P02AtanP1 : Rat := ((33083494822391670409 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G022082P02AtanP2 : Rat := ((1094517629663216463580317650105286227281 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G022082P02AtanP3 : Rat := ((36210468333979425644392493082919481273445534988683216227929 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G022082P02AtanP4 : Rat := ((1197968841643585863903244328484161771675278067041559266203236808955066388652961 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G022082P02AtanP5 : Rat := ((39632995969902119844131179957948235124793730187513815617947801506496303737753760513533800193931049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G022082P02AtanP6 : Rat := ((1311198016966126721451564254196848489998934084528834534393018004262686467226816005302477783759524288973809531279629041 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G022082P02AtanH6_exact : hsum (-q11EdgeS004G022082P02AtanDown ^ 2) 6 0 = q11EdgeS004G022082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G022082P02AtanDown = N3.frac (5751825347) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5751825347 : Int) * (5751825347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33083494822391670409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanDown) = N3.frac (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P02AtanDown ^ 2) = (q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanDown) := pow_two q11EdgeS004G022082P02AtanDown
  have hBridge8 : (q11EdgeS004G022082P02AtanDown ^ 2) = N3.frac (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P02AtanDown ^ 2)) = N3.frac (-33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G022082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G022082P02AtanH5_exact : hsum (-q11EdgeS004G022082P02AtanDown ^ 2) 5 1 = q11EdgeS004G022082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G022082P02AtanDown = N3.frac (5751825347) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5751825347 : Int) * (5751825347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33083494822391670409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanDown) = N3.frac (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P02AtanDown ^ 2) = (q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanDown) := pow_two q11EdgeS004G022082P02AtanDown
  have hBridge8 : (q11EdgeS004G022082P02AtanDown ^ 2) = N3.frac (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P02AtanDown ^ 2)) = N3.frac (-33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-33083494822391670409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P02AtanDown ^ 2)) * q11EdgeS004G022082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G022082P02AtanDown ^ 2)) * q11EdgeS004G022082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G022082P02AtanDown ^ 2)) * q11EdgeS004G022082P02AtanH6)) = q11EdgeS004G022082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P02AtanDown ^ 2) 5 0 q11EdgeS004G022082P02AtanH6 q11EdgeS004G022082P02AtanH5 q11EdgeS004G022082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3bcbb6fef1931cd0 : q11EdgeS004G022082P02AtanH4 = N3.frac (3324248252486828705408303) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G022082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P02AtanH4_exact : hsum (-q11EdgeS004G022082P02AtanDown ^ 2) 4 2 = q11EdgeS004G022082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G022082P02AtanDown = N3.frac (5751825347) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5751825347 : Int) * (5751825347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33083494822391670409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanDown) = N3.frac (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P02AtanDown ^ 2) = (q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanDown) := pow_two q11EdgeS004G022082P02AtanDown
  have hBridge8 : (q11EdgeS004G022082P02AtanDown ^ 2) = N3.frac (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P02AtanDown ^ 2)) = N3.frac (-33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P02AtanH4 = N3.frac (3324248252486828705408303) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3bcbb6fef1931cd0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-33083494822391670409 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-33083494822391670409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P02AtanDown ^ 2)) * q11EdgeS004G022082P02AtanH5) = N3.frac (-33083494822391670409) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-33083494822391670409 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324248252486828705408303 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G022082P02AtanDown ^ 2)) * q11EdgeS004G022082P02AtanH5)) = N3.frac (3324248252486828705408303) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324248252486828705408303 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324248252486828705408303 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G022082P02AtanDown ^ 2)) * q11EdgeS004G022082P02AtanH5)) = q11EdgeS004G022082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P02AtanDown ^ 2) 4 1 q11EdgeS004G022082P02AtanH5 q11EdgeS004G022082P02AtanH4 q11EdgeS004G022082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1be7aacbdfcf8219 : q11EdgeS004G022082P02AtanH3 = N3.frac (9042271536736015358494901183181863913185246568175) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G022082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P02AtanH3_exact : hsum (-q11EdgeS004G022082P02AtanDown ^ 2) 3 3 = q11EdgeS004G022082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G022082P02AtanDown = N3.frac (5751825347) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5751825347 : Int) * (5751825347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33083494822391670409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanDown) = N3.frac (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P02AtanDown ^ 2) = (q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanDown) := pow_two q11EdgeS004G022082P02AtanDown
  have hBridge8 : (q11EdgeS004G022082P02AtanDown ^ 2) = N3.frac (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P02AtanDown ^ 2)) = N3.frac (-33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P02AtanH3 = N3.frac (9042271536736015358494901183181863913185246568175) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1be7aacbdfcf8219
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P02AtanH4 = N3.frac (3324248252486828705408303) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3bcbb6fef1931cd0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-33083494822391670409 : Int) * (3324248252486828705408303 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-109977749849492555771245607162467276548005927 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P02AtanDown ^ 2)) * q11EdgeS004G022082P02AtanH4) = N3.frac (-109977749849492555771245607162467276548005927) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-109977749849492555771245607162467276548005927 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042271536736015358494901183181863913185246568175 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G022082P02AtanDown ^ 2)) * q11EdgeS004G022082P02AtanH4)) = N3.frac (9042271536736015358494901183181863913185246568175) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042271536736015358494901183181863913185246568175 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042271536736015358494901183181863913185246568175 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G022082P02AtanDown ^ 2)) * q11EdgeS004G022082P02AtanH4)) = q11EdgeS004G022082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P02AtanDown ^ 2) 3 2 q11EdgeS004G022082P02AtanH4 q11EdgeS004G022082P02AtanH3 q11EdgeS004G022082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cb75db518fd12a0d : q11EdgeS004G022082P02AtanH2 = N3.frac (19130145123585601491083719445278576099955339049921685178467987283628480637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G022082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P02AtanH2_exact : hsum (-q11EdgeS004G022082P02AtanDown ^ 2) 2 4 = q11EdgeS004G022082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G022082P02AtanDown = N3.frac (5751825347) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5751825347 : Int) * (5751825347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33083494822391670409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanDown) = N3.frac (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P02AtanDown ^ 2) = (q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanDown) := pow_two q11EdgeS004G022082P02AtanDown
  have hBridge8 : (q11EdgeS004G022082P02AtanDown ^ 2) = N3.frac (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P02AtanDown ^ 2)) = N3.frac (-33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P02AtanH2 = N3.frac (19130145123585601491083719445278576099955339049921685178467987283628480637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cb75db518fd12a0d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P02AtanH3 = N3.frac (9042271536736015358494901183181863913185246568175) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1be7aacbdfcf8219
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-33083494822391670409 : Int) * (9042271536736015358494901183181863913185246568175 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-299149943568265537084760990667690847827004186925270488505972948633575 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P02AtanDown ^ 2)) * q11EdgeS004G022082P02AtanH3) = N3.frac (-299149943568265537084760990667690847827004186925270488505972948633575) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-299149943568265537084760990667690847827004186925270488505972948633575 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19130145123585601491083719445278576099955339049921685178467987283628480637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G022082P02AtanDown ^ 2)) * q11EdgeS004G022082P02AtanH3)) = N3.frac (19130145123585601491083719445278576099955339049921685178467987283628480637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19130145123585601491083719445278576099955339049921685178467987283628480637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19130145123585601491083719445278576099955339049921685178467987283628480637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G022082P02AtanDown ^ 2)) * q11EdgeS004G022082P02AtanH3)) = q11EdgeS004G022082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P02AtanDown ^ 2) 2 3 q11EdgeS004G022082P02AtanH3 q11EdgeS004G022082P02AtanH2 q11EdgeS004G022082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4419d32a899c192b : q11EdgeS004G022082P02AtanH1 = N3.frac (9636339867664145790296895530542640056300172015299395143805869352740612898945275654221281835800347) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G022082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P02AtanH1_exact : hsum (-q11EdgeS004G022082P02AtanDown ^ 2) 1 5 = q11EdgeS004G022082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G022082P02AtanDown = N3.frac (5751825347) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5751825347 : Int) * (5751825347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33083494822391670409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanDown) = N3.frac (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P02AtanDown ^ 2) = (q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanDown) := pow_two q11EdgeS004G022082P02AtanDown
  have hBridge8 : (q11EdgeS004G022082P02AtanDown ^ 2) = N3.frac (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P02AtanDown ^ 2)) = N3.frac (-33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P02AtanH1 = N3.frac (9636339867664145790296895530542640056300172015299395143805869352740612898945275654221281835800347) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4419d32a899c192b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P02AtanH2 = N3.frac (19130145123585601491083719445278576099955339049921685178467987283628480637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cb75db518fd12a0d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-33083494822391670409 : Int) * (19130145123585601491083719445278576099955339049921685178467987283628480637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-632892057147745508768807839518898254998778926909345603634776301042504479098702327629142370533 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P02AtanDown ^ 2)) * q11EdgeS004G022082P02AtanH2) = N3.frac (-632892057147745508768807839518898254998778926909345603634776301042504479098702327629142370533) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-632892057147745508768807839518898254998778926909345603634776301042504479098702327629142370533 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636339867664145790296895530542640056300172015299395143805869352740612898945275654221281835800347 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G022082P02AtanDown ^ 2)) * q11EdgeS004G022082P02AtanH2)) = N3.frac (9636339867664145790296895530542640056300172015299395143805869352740612898945275654221281835800347) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636339867664145790296895530542640056300172015299395143805869352740612898945275654221281835800347 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636339867664145790296895530542640056300172015299395143805869352740612898945275654221281835800347 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G022082P02AtanDown ^ 2)) * q11EdgeS004G022082P02AtanH2)) = q11EdgeS004G022082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P02AtanDown ^ 2) 1 4 q11EdgeS004G022082P02AtanH2 q11EdgeS004G022082P02AtanH1 q11EdgeS004G022082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_26e62ddd2a4b9eda : q11EdgeS004G022082P02AtanH0 = N3.frac (8737470090312321036913334361144864093826026286181248795368793709233073230430204074269734851671437882479044387703687684237) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G022082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P02AtanH0_exact : hsum (-q11EdgeS004G022082P02AtanDown ^ 2) 0 6 = q11EdgeS004G022082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G022082P02AtanDown = N3.frac (5751825347) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5751825347 : Int) * (5751825347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33083494822391670409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanDown) = N3.frac (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P02AtanDown ^ 2) = (q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanDown) := pow_two q11EdgeS004G022082P02AtanDown
  have hBridge8 : (q11EdgeS004G022082P02AtanDown ^ 2) = N3.frac (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P02AtanDown ^ 2)) = N3.frac (-33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P02AtanH0 = N3.frac (8737470090312321036913334361144864093826026286181248795368793709233073230430204074269734851671437882479044387703687684237) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_26e62ddd2a4b9eda
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P02AtanH1 = N3.frac (9636339867664145790296895530542640056300172015299395143805869352740612898945275654221281835800347) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4419d32a899c192b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-33083494822391670409 : Int) * (9636339867664145790296895530542640056300172015299395143805869352740612898945275654221281835800347 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-318803800118673201665571462983703588456694437168657715419836092458029617017350917492833011841010026233435426751831923 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P02AtanDown ^ 2)) * q11EdgeS004G022082P02AtanH1) = N3.frac (-318803800118673201665571462983703588456694437168657715419836092458029617017350917492833011841010026233435426751831923) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-318803800118673201665571462983703588456694437168657715419836092458029617017350917492833011841010026233435426751831923 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737470090312321036913334361144864093826026286181248795368793709233073230430204074269734851671437882479044387703687684237 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G022082P02AtanDown ^ 2)) * q11EdgeS004G022082P02AtanH1)) = N3.frac (8737470090312321036913334361144864093826026286181248795368793709233073230430204074269734851671437882479044387703687684237) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737470090312321036913334361144864093826026286181248795368793709233073230430204074269734851671437882479044387703687684237 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737470090312321036913334361144864093826026286181248795368793709233073230430204074269734851671437882479044387703687684237 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G022082P02AtanDown ^ 2)) * q11EdgeS004G022082P02AtanH1)) = q11EdgeS004G022082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P02AtanDown ^ 2) 0 5 q11EdgeS004G022082P02AtanH1 q11EdgeS004G022082P02AtanH0 q11EdgeS004G022082P02AtanH1_exact hBridge33
theorem q11EdgeS004G022082P02AtanP0_exact : (q11EdgeS004G022082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G022082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G022082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G022082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_80d63ee602bb56e2 : q11EdgeS004G022082P02AtanP1 = N3.frac (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G022082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P02AtanP1_exact : (q11EdgeS004G022082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G022082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G022082P02AtanP1 = N3.frac (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_80d63ee602bb56e2
  have hBridge2 : q11EdgeS004G022082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G022082P02AtanDown = N3.frac (5751825347) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5751825347 : Int) * (5751825347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33083494822391670409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanDown) = N3.frac (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P02AtanDown ^ 2) = (q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanDown) := pow_two q11EdgeS004G022082P02AtanDown
  have hBridge10 : (q11EdgeS004G022082P02AtanDown ^ 2) = N3.frac (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (33083494822391670409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33083494822391670409 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P02AtanP0 * (q11EdgeS004G022082P02AtanDown ^ 2)) = N3.frac (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33083494822391670409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (33083494822391670409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P02AtanP0 * (q11EdgeS004G022082P02AtanDown ^ 2)) = q11EdgeS004G022082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P02AtanDown ^ 2) 0 q11EdgeS004G022082P02AtanP0 q11EdgeS004G022082P02AtanP1 q11EdgeS004G022082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cf97fc072680cbdd : q11EdgeS004G022082P02AtanP2 = N3.frac (1094517629663216463580317650105286227281) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G022082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P02AtanP2_exact : (q11EdgeS004G022082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G022082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G022082P02AtanP2 = N3.frac (1094517629663216463580317650105286227281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cf97fc072680cbdd
  have hBridge2 : q11EdgeS004G022082P02AtanP1 = N3.frac (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_80d63ee602bb56e2
  have hBridge3 : q11EdgeS004G022082P02AtanDown = N3.frac (5751825347) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5751825347 : Int) * (5751825347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33083494822391670409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanDown) = N3.frac (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P02AtanDown ^ 2) = (q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanDown) := pow_two q11EdgeS004G022082P02AtanDown
  have hBridge10 : (q11EdgeS004G022082P02AtanDown ^ 2) = N3.frac (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33083494822391670409 : Int) * (33083494822391670409 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1094517629663216463580317650105286227281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P02AtanP1 * (q11EdgeS004G022082P02AtanDown ^ 2)) = N3.frac (1094517629663216463580317650105286227281) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1094517629663216463580317650105286227281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1094517629663216463580317650105286227281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P02AtanP1 * (q11EdgeS004G022082P02AtanDown ^ 2)) = q11EdgeS004G022082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P02AtanDown ^ 2) 1 q11EdgeS004G022082P02AtanP1 q11EdgeS004G022082P02AtanP2 q11EdgeS004G022082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_992ef22f0f64f302 : q11EdgeS004G022082P02AtanP3 = N3.frac (36210468333979425644392493082919481273445534988683216227929) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G022082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P02AtanP3_exact : (q11EdgeS004G022082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G022082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G022082P02AtanP3 = N3.frac (36210468333979425644392493082919481273445534988683216227929) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_992ef22f0f64f302
  have hBridge2 : q11EdgeS004G022082P02AtanP2 = N3.frac (1094517629663216463580317650105286227281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cf97fc072680cbdd
  have hBridge3 : q11EdgeS004G022082P02AtanDown = N3.frac (5751825347) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5751825347 : Int) * (5751825347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33083494822391670409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanDown) = N3.frac (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P02AtanDown ^ 2) = (q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanDown) := pow_two q11EdgeS004G022082P02AtanDown
  have hBridge10 : (q11EdgeS004G022082P02AtanDown ^ 2) = N3.frac (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1094517629663216463580317650105286227281 : Int) * (33083494822391670409 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (36210468333979425644392493082919481273445534988683216227929 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P02AtanP2 * (q11EdgeS004G022082P02AtanDown ^ 2)) = N3.frac (36210468333979425644392493082919481273445534988683216227929) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36210468333979425644392493082919481273445534988683216227929 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (36210468333979425644392493082919481273445534988683216227929 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P02AtanP2 * (q11EdgeS004G022082P02AtanDown ^ 2)) = q11EdgeS004G022082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P02AtanDown ^ 2) 2 q11EdgeS004G022082P02AtanP2 q11EdgeS004G022082P02AtanP3 q11EdgeS004G022082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a12ab2ebd669e797 : q11EdgeS004G022082P02AtanP4 = N3.frac (1197968841643585863903244328484161771675278067041559266203236808955066388652961) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G022082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P02AtanP4_exact : (q11EdgeS004G022082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G022082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G022082P02AtanP4 = N3.frac (1197968841643585863903244328484161771675278067041559266203236808955066388652961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a12ab2ebd669e797
  have hBridge2 : q11EdgeS004G022082P02AtanP3 = N3.frac (36210468333979425644392493082919481273445534988683216227929) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_992ef22f0f64f302
  have hBridge3 : q11EdgeS004G022082P02AtanDown = N3.frac (5751825347) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5751825347 : Int) * (5751825347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33083494822391670409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanDown) = N3.frac (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P02AtanDown ^ 2) = (q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanDown) := pow_two q11EdgeS004G022082P02AtanDown
  have hBridge10 : (q11EdgeS004G022082P02AtanDown ^ 2) = N3.frac (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36210468333979425644392493082919481273445534988683216227929 : Int) * (33083494822391670409 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1197968841643585863903244328484161771675278067041559266203236808955066388652961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P02AtanP3 * (q11EdgeS004G022082P02AtanDown ^ 2)) = N3.frac (1197968841643585863903244328484161771675278067041559266203236808955066388652961) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1197968841643585863903244328484161771675278067041559266203236808955066388652961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1197968841643585863903244328484161771675278067041559266203236808955066388652961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P02AtanP3 * (q11EdgeS004G022082P02AtanDown ^ 2)) = q11EdgeS004G022082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P02AtanDown ^ 2) 3 q11EdgeS004G022082P02AtanP3 q11EdgeS004G022082P02AtanP4 q11EdgeS004G022082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_de9c310b36df29ae : q11EdgeS004G022082P02AtanP5 = N3.frac (39632995969902119844131179957948235124793730187513815617947801506496303737753760513533800193931049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G022082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P02AtanP5_exact : (q11EdgeS004G022082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G022082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G022082P02AtanP5 = N3.frac (39632995969902119844131179957948235124793730187513815617947801506496303737753760513533800193931049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_de9c310b36df29ae
  have hBridge2 : q11EdgeS004G022082P02AtanP4 = N3.frac (1197968841643585863903244328484161771675278067041559266203236808955066388652961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a12ab2ebd669e797
  have hBridge3 : q11EdgeS004G022082P02AtanDown = N3.frac (5751825347) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5751825347 : Int) * (5751825347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33083494822391670409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanDown) = N3.frac (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P02AtanDown ^ 2) = (q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanDown) := pow_two q11EdgeS004G022082P02AtanDown
  have hBridge10 : (q11EdgeS004G022082P02AtanDown ^ 2) = N3.frac (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1197968841643585863903244328484161771675278067041559266203236808955066388652961 : Int) * (33083494822391670409 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (39632995969902119844131179957948235124793730187513815617947801506496303737753760513533800193931049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P02AtanP4 * (q11EdgeS004G022082P02AtanDown ^ 2)) = N3.frac (39632995969902119844131179957948235124793730187513815617947801506496303737753760513533800193931049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39632995969902119844131179957948235124793730187513815617947801506496303737753760513533800193931049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (39632995969902119844131179957948235124793730187513815617947801506496303737753760513533800193931049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P02AtanP4 * (q11EdgeS004G022082P02AtanDown ^ 2)) = q11EdgeS004G022082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P02AtanDown ^ 2) 4 q11EdgeS004G022082P02AtanP4 q11EdgeS004G022082P02AtanP5 q11EdgeS004G022082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_51e1e191a9b35a66 : q11EdgeS004G022082P02AtanP6 = N3.frac (1311198016966126721451564254196848489998934084528834534393018004262686467226816005302477783759524288973809531279629041) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G022082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P02AtanP6_exact : (q11EdgeS004G022082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G022082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G022082P02AtanP6 = N3.frac (1311198016966126721451564254196848489998934084528834534393018004262686467226816005302477783759524288973809531279629041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_51e1e191a9b35a66
  have hBridge2 : q11EdgeS004G022082P02AtanP5 = N3.frac (39632995969902119844131179957948235124793730187513815617947801506496303737753760513533800193931049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_de9c310b36df29ae
  have hBridge3 : q11EdgeS004G022082P02AtanDown = N3.frac (5751825347) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5751825347 : Int) * (5751825347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33083494822391670409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanDown) = N3.frac (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P02AtanDown ^ 2) = (q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanDown) := pow_two q11EdgeS004G022082P02AtanDown
  have hBridge10 : (q11EdgeS004G022082P02AtanDown ^ 2) = N3.frac (33083494822391670409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39632995969902119844131179957948235124793730187513815617947801506496303737753760513533800193931049 : Int) * (33083494822391670409 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1311198016966126721451564254196848489998934084528834534393018004262686467226816005302477783759524288973809531279629041 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P02AtanP5 * (q11EdgeS004G022082P02AtanDown ^ 2)) = N3.frac (1311198016966126721451564254196848489998934084528834534393018004262686467226816005302477783759524288973809531279629041) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1311198016966126721451564254196848489998934084528834534393018004262686467226816005302477783759524288973809531279629041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1311198016966126721451564254196848489998934084528834534393018004262686467226816005302477783759524288973809531279629041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P02AtanP5 * (q11EdgeS004G022082P02AtanDown ^ 2)) = q11EdgeS004G022082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P02AtanDown ^ 2) 5 q11EdgeS004G022082P02AtanP5 q11EdgeS004G022082P02AtanP6 q11EdgeS004G022082P02AtanP5_exact hBridge19
def q11EdgeS004G022082P02AtanSeries : QI := ⟨((197457851172008492822880182941712475594796756552092080777656060821510516131965323340089282316404772502730651552197204668758666393200833569310249289003565653 : Rat) / (45045 * 2 ^ 507)), ((197457851189173918048586274032260688024765439220048248255063576793710139628709658819056264904327077574950019609442746287904328665477185317677392636898180523 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G022082P02AtanShifted : QI := ⟨((853362106207582203816028645465675486091116924123362588473731068335213704249131059689561894933375633806948700821886973580999604059656683121110142815928506707223392567787589 : Rat) / (4295825958251953125 * 2 ^ 507)), ((170672421241843845266924671272279603126777765838434741235343979437298647617430191382749585769700496814371748744104082085971495951552149469516775874529783583148687750679743 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS004G022082P02AtanPositive : QI := ⟨((394790786240101880562493508118965476388100964970450184494338206272482044623407251307890207875316284227783447203109128226778240754007716141008218558541870326604362047468353 : Rat) / (859165191650390625 * 2 ^ 507)), ((1973953931202146425340061877951284879167282108942888163454196378827215748986445000179401864970116997314759706972578757716566321331333925656527658409556069453485654245539771 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G022082P02AtanValue : QI := ⟨((602909828957 : Rat) / 549755813888), ((301454914479 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_6e8a1d8e2a1e15df : q11EdgeS004G022082P02AtanSeries.lo = N3.frac (197457851172008492822880182941712475594796756552092080777656060821510516131965323340089282316404772502730651552197204668758666393200833569310249289003565653) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G022082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_10878182d8b02205 : q11EdgeS004G022082P02AtanSeries.hi = N3.frac (197457851189173918048586274032260688024765439220048248255063576793710139628709658819056264904327077574950019609442746287904328665477185317677392636898180523) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G022082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P02AtanSeries_exact : atser q11EdgeS004G022082P02AtanRatio = q11EdgeS004G022082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G022082P02AtanRatio q11EdgeS004G022082P02AtanDown q11EdgeS004G022082P02AtanUp q11EdgeS004G022082P02AtanH0 q11EdgeS004G022082P02AtanP6 q11EdgeS004G022082P02AtanSeries
    q11EdgeS004G022082P02AtanDown_exact q11EdgeS004G022082P02AtanUp_exact q11EdgeS004G022082P02AtanH0_exact q11EdgeS004G022082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P02AtanDown = N3.frac (5751825347) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G022082P02AtanUp = N3.frac (11503650695) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G022082P02AtanH0 = N3.frac (8737470090312321036913334361144864093826026286181248795368793709233073230430204074269734851671437882479044387703687684237) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_26e62ddd2a4b9eda
  have hBridge7 : q11EdgeS004G022082P02AtanP6 = N3.frac (1311198016966126721451564254196848489998934084528834534393018004262686467226816005302477783759524288973809531279629041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_51e1e191a9b35a66
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (5751825347 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5751825347 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G022082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (5751825347 : Int) * (8737470090312321036913334361144864093826026286181248795368793709233073230430204074269734851671437882479044387703687684237 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (50256401934112787286519439220719081233738724201145582657315443869580938537495619508767331434813061728378974705532165947566108955239 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanH0) = N3.frac (50256401934112787286519439220719081233738724201145582657315443869580938537495619508767331434813061728378974705532165947566108955239) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5751825347 : Int) * (1311198016966126721451564254196848489998934084528834534393018004262686467226816005302477783759524288973809531279629041 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (7541781988921903716859115910088584272294545070375191027290704216745474068509085097404078118532416757981710281164359662781102227 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanP6) = N3.frac (7541781988921903716859115910088584272294545070375191027290704216745474068509085097404078118532416757981710281164359662781102227) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7541781988921903716859115910088584272294545070375191027290704216745474068509085097404078118532416757981710281164359662781102227 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (7541781988921903716859115910088584272294545070375191027290704216745474068509085097404078118532416757981710281164359662781102227 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanP6) / (13 : Rat)) = N3.frac (7541781988921903716859115910088584272294545070375191027290704216745474068509085097404078118532416757981710281164359662781102227) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((50256401934112787286519439220719081233738724201145582657315443869580938537495619508767331434813061728378974705532165947566108955239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (7541781988921903716859115910088584272294545070375191027290704216745474068509085097404078118532416757981710281164359662781102227 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (197457851172008492822880182941712475594796756552092080777656060821510516131965323340089282316404772502730651552197204668758666393200833569310249289003565653 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanH0) - ((q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanP6) / (13 : Rat))) = N3.frac (197457851172008492822880182941712475594796756552092080777656060821510516131965323340089282316404772502730651552197204668758666393200833569310249289003565653) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((50256401934112787286519439220719081233738724201145582657315443869580938537495619508767331434813061728378974705532165947566108955239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (7541781988921903716859115910088584272294545070375191027290704216745474068509085097404078118532416757981710281164359662781102227 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (197457851172008492822880235206261658823589514385765337691545067822707853832039142464669504362540067270690376562458566098406799206453082038322712362041998763 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanH0) + ((q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanP6) / (13 : Rat))) = N3.frac (197457851172008492822880235206261658823589514385765337691545067822707853832039142464669504362540067270690376562458566098406799206453082038322712362041998763) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11503650695 : Int) * 549755813888 - (5751825347 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G022082P02AtanUp - q11EdgeS004G022082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((197457851172008492822880235206261658823589514385765337691545067822707853832039142464669504362540067270690376562458566098406799206453082038322712362041998763 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (197457851189173918048586274032260688024765439220048248255063576793710139628709658819056264904327077574950019609442746287904328665477185317677392636898180523 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanH0) + ((q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G022082P02AtanUp - q11EdgeS004G022082P02AtanDown)) = N3.frac (197457851189173918048586274032260688024765439220048248255063576793710139628709658819056264904327077574950019609442746287904328665477185317677392636898180523) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G022082P02AtanSeries.lo = N3.frac (197457851172008492822880182941712475594796756552092080777656060821510516131965323340089282316404772502730651552197204668758666393200833569310249289003565653) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6e8a1d8e2a1e15df
  have hBridge52 : q11EdgeS004G022082P02AtanSeries.hi = N3.frac (197457851189173918048586274032260688024765439220048248255063576793710139628709658819056264904327077574950019609442746287904328665477185317677392636898180523) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_10878182d8b02205
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (197457851172008492822880182941712475594796756552092080777656060821510516131965323340089282316404772502730651552197204668758666393200833569310249289003565653 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (197457851172008492822880182941712475594796756552092080777656060821510516131965323340089282316404772502730651552197204668758666393200833569310249289003565653 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanH0) - ((q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanP6) / (13 : Rat))) = q11EdgeS004G022082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (197457851189173918048586274032260688024765439220048248255063576793710139628709658819056264904327077574950019609442746287904328665477185317677392636898180523 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (197457851189173918048586274032260688024765439220048248255063576793710139628709658819056264904327077574950019609442746287904328665477185317677392636898180523 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanH0) + ((q11EdgeS004G022082P02AtanDown * q11EdgeS004G022082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G022082P02AtanUp - q11EdgeS004G022082P02AtanDown)) = q11EdgeS004G022082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_82711888b69bec84 : q11EdgeS004G022082P02AtanShifted.lo = N3.frac (853362106207582203816028645465675486091116924123362588473731068335213704249131059689561894933375633806948700821886973580999604059656683121110142815928506707223392567787589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G022082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a3d330826525f3aa : q11EdgeS004G022082P02AtanShifted.hi = N3.frac (170672421241843845266924671272279603126777765838434741235343979437298647617430191382749585769700496814371748744104082085971495951552149469516775874529783583148687750679743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G022082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P02AtanShifted_exact : atanS q11EdgeS004G022082P02AtanReduced = q11EdgeS004G022082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G022082P02AtanReduced q11EdgeS004G022082P02AtanRatio q11EdgeS004G022082P02AtanIndex q11EdgeS004G022082P02AtanSeries q11EdgeS004G022082P02AtanShifted
    q11EdgeS004G022082P02AtanIndex_exact q11EdgeS004G022082P02AtanRatio_exact q11EdgeS004G022082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G022082P02AtanSeries.lo = N3.frac (197457851172008492822880182941712475594796756552092080777656060821510516131965323340089282316404772502730651552197204668758666393200833569310249289003565653) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6e8a1d8e2a1e15df
  have hBridge9 : q11EdgeS004G022082P02AtanSeries.hi = N3.frac (197457851189173918048586274032260688024765439220048248255063576793710139628709658819056264904327077574950019609442746287904328665477185317677392636898180523) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_10878182d8b02205
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (197457851172008492822880182941712475594796756552092080777656060821510516131965323340089282316404772502730651552197204668758666393200833569310249289003565653 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (853362106207582203816028645465675486091116924123362588473731068335213704249131059689561894933375633806948700821886973580999604059656683121110142815928506707223392567787589 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G022082P02AtanSeries.lo) = N3.frac (853362106207582203816028645465675486091116924123362588473731068335213704249131059689561894933375633806948700821886973580999604059656683121110142815928506707223392567787589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (197457851189173918048586274032260688024765439220048248255063576793710139628709658819056264904327077574950019609442746287904328665477185317677392636898180523 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (170672421241843845266924671272279603126777765838434741235343979437298647617430191382749585769700496814371748744104082085971495951552149469516775874529783583148687750679743 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G022082P02AtanSeries.hi) = N3.frac (170672421241843845266924671272279603126777765838434741235343979437298647617430191382749585769700496814371748744104082085971495951552149469516775874529783583148687750679743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G022082P02AtanShifted.lo = N3.frac (853362106207582203816028645465675486091116924123362588473731068335213704249131059689561894933375633806948700821886973580999604059656683121110142815928506707223392567787589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_82711888b69bec84
  have hBridge21 : q11EdgeS004G022082P02AtanShifted.hi = N3.frac (170672421241843845266924671272279603126777765838434741235343979437298647617430191382749585769700496814371748744104082085971495951552149469516775874529783583148687750679743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a3d330826525f3aa
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (853362106207582203816028645465675486091116924123362588473731068335213704249131059689561894933375633806948700821886973580999604059656683121110142815928506707223392567787589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (853362106207582203816028645465675486091116924123362588473731068335213704249131059689561894933375633806948700821886973580999604059656683121110142815928506707223392567787589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G022082P02AtanSeries.lo) = q11EdgeS004G022082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (170672421241843845266924671272279603126777765838434741235343979437298647617430191382749585769700496814371748744104082085971495951552149469516775874529783583148687750679743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (170672421241843845266924671272279603126777765838434741235343979437298647617430191382749585769700496814371748744104082085971495951552149469516775874529783583148687750679743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G022082P02AtanSeries.hi) = q11EdgeS004G022082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G022082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8bea26c948da824f : q11EdgeS004G022082P02AtanPositive.lo = N3.frac (394790786240101880562493508118965476388100964970450184494338206272482044623407251307890207875316284227783447203109128226778240754007716141008218558541870326604362047468353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G022082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_69c176f7b6f889ed : q11EdgeS004G022082P02AtanPositive.hi = N3.frac (1973953931202146425340061877951284879167282108942888163454196378827215748986445000179401864970116997314759706972578757716566321331333925656527658409556069453485654245539771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G022082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P02AtanPositive_exact : atanP q11EdgeS004G022082P02AtanMagnitude = q11EdgeS004G022082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G022082P02AtanMagnitude q11EdgeS004G022082P02AtanReduced q11EdgeS004G022082P02AtanShifted q11EdgeS004G022082P02AtanPositive
    q11EdgeS004G022082P02AtanReduced_exact q11EdgeS004G022082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P02AtanMagnitude = N3.frac (9002772954605417978269) (4619745136950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4619745136950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619745136949999999999 rfl
  have hInt7 : (1 : Int) * 4619745136950000000000 < (9002772954605417978269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4383027817655417978268 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G022082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G022082P02AtanShifted.lo = N3.frac (853362106207582203816028645465675486091116924123362588473731068335213704249131059689561894933375633806948700821886973580999604059656683121110142815928506707223392567787589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_82711888b69bec84
  have hBridge24 : q11EdgeS004G022082P02AtanShifted.hi = N3.frac (170672421241843845266924671272279603126777765838434741235343979437298647617430191382749585769700496814371748744104082085971495951552149469516775874529783583148687750679743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a3d330826525f3aa
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (170672421241843845266924671272279603126777765838434741235343979437298647617430191382749585769700496814371748744104082085971495951552149469516775874529783583148687750679743 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (394790786240101880562493508118965476388100964970450184494338206272482044623407251307890207875316284227783447203109128226778240754007716141008218558541870326604362047468353 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G022082P02AtanShifted.hi) = N3.frac (394790786240101880562493508118965476388100964970450184494338206272482044623407251307890207875316284227783447203109128226778240754007716141008218558541870326604362047468353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (853362106207582203816028645465675486091116924123362588473731068335213704249131059689561894933375633806948700821886973580999604059656683121110142815928506707223392567787589 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1973953931202146425340061877951284879167282108942888163454196378827215748986445000179401864970116997314759706972578757716566321331333925656527658409556069453485654245539771 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G022082P02AtanShifted.lo) = N3.frac (1973953931202146425340061877951284879167282108942888163454196378827215748986445000179401864970116997314759706972578757716566321331333925656527658409556069453485654245539771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G022082P02AtanPositive.lo = N3.frac (394790786240101880562493508118965476388100964970450184494338206272482044623407251307890207875316284227783447203109128226778240754007716141008218558541870326604362047468353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8bea26c948da824f
  have hBridge46 : q11EdgeS004G022082P02AtanPositive.hi = N3.frac (1973953931202146425340061877951284879167282108942888163454196378827215748986445000179401864970116997314759706972578757716566321331333925656527658409556069453485654245539771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_69c176f7b6f889ed
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (394790786240101880562493508118965476388100964970450184494338206272482044623407251307890207875316284227783447203109128226778240754007716141008218558541870326604362047468353 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (394790786240101880562493508118965476388100964970450184494338206272482044623407251307890207875316284227783447203109128226778240754007716141008218558541870326604362047468353 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G022082P02AtanShifted.hi) = q11EdgeS004G022082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1973953931202146425340061877951284879167282108942888163454196378827215748986445000179401864970116997314759706972578757716566321331333925656527658409556069453485654245539771 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1973953931202146425340061877951284879167282108942888163454196378827215748986445000179401864970116997314759706972578757716566321331333925656527658409556069453485654245539771 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G022082P02AtanShifted.lo) = q11EdgeS004G022082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G022082P02AtanValue_exact : atanI q11EdgeS004G022082P02AtanArgument = q11EdgeS004G022082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G022082P02AtanArgument q11EdgeS004G022082P02AtanMagnitude q11EdgeS004G022082P02AtanPositive q11EdgeS004G022082P02AtanValue
    q11EdgeS004G022082P02AtanMagnitude_exact q11EdgeS004G022082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P02AtanArgument = N3.frac (9002772954605417978269) (4619745136950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4619745136950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619745136949999999999 rfl
  have hInt7 : (0 : Int) * 4619745136950000000000 ≤ (9002772954605417978269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9002772954605417978269 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G022082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G022082P02AtanPositive.lo = N3.frac (394790786240101880562493508118965476388100964970450184494338206272482044623407251307890207875316284227783447203109128226778240754007716141008218558541870326604362047468353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8bea26c948da824f
  have hBridge10 : q11EdgeS004G022082P02AtanPositive.hi = N3.frac (1973953931202146425340061877951284879167282108942888163454196378827215748986445000179401864970116997314759706972578757716566321331333925656527658409556069453485654245539771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_69c176f7b6f889ed
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1205819657914 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (394790786240101880562493508118965476388100964970450184494338206272482044623407251307890207875316284227783447203109128226778240754007716141008218558541870326604362047468353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 332430035537532347944886300812173997131026707417767219621341545843824685175130047323340885383446763986667577488794341902198512010230052068756026073542073553964986875772928 rfl
  have hInt13 : (394790786240101880562493508118965476388100964970450184494338206272482044623407251307890207875316284227783447203109128226778240754007716141008218558541870326604362047468353 : Int) * 1099511627776 < ((1205819657914 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27555022891866359415328860060870934049634037123272461634212310786766981961218989113956236952540425366022097038856887098314650394822212408995886829933126446035013124227071 rfl
  have hBridge14 : (rdn q11EdgeS004G022082P02AtanPositive.lo) = N3.frac (1205819657914) 1099511627776 := root129_rdn_cert (1205819657914 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1205819657916 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1973953931202146425340061877951284879167282108942888163454196378827215748986445000179401864970116997314759706972578757716566321331333925656527658409556069453485654245539771 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1662150189561899947122023220468542774868770568183669821481737066019450412443324567373601519303898323291376084161212554900434930726306450329988804911482416577758799956279295 rfl
  have hInt17 : (1973953931202146425340061877951284879167282108942888163454196378827215748986445000179401864970116997314759706972578757716566321331333925656527658409556069453485654245539771 : Int) * 1099511627776 ≤ (1205819657916 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 137775102585093589679052583896681881034533154521528584796032217133507923238420614812884092376037623472072288477043590102130881298954872058770759605893583422241200043720704 rfl
  have hBridge18 : (rup q11EdgeS004G022082P02AtanPositive.hi) = N3.frac (1205819657916) 1099511627776 := root129_rup_cert (1205819657916 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G022082P02AtanValue.lo = N3.frac (602909828957) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G022082P02AtanValue.hi = N3.frac (301454914479) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1205819657914 : Int) * 549755813888 = (602909828957 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G022082P02AtanPositive.lo) = q11EdgeS004G022082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1205819657916 : Int) * 274877906944 = (301454914479 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G022082P02AtanPositive.hi) = q11EdgeS004G022082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G022082P02 : EV := ⟨⟨((199040955505 : Rat) / 1099511627776), ((49760238883 : Rat) / 274877906944)⟩, ⟨((304644315857 : Rat) / 549755813888), ((304644315865 : Rat) / 549755813888)⟩, ⟨((602909828957 : Rat) / 549755813888), ((301454914479 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G022082P02AtU_exact : edge q11EdgeS004G022082P02U q11EdgeS004G022082Y = q11EdgeS004G022082P02 := by
  refine q11Edge082_exact q11EdgeS004G022082P02U q11EdgeS004G022082Y q11EdgeS004G022082P02LogArgument q11EdgeS004G022082P02AtanArgument q11EdgeS004G022082P02LogValue q11EdgeS004G022082P02AtanValue q11EdgeS004G022082P02
    q11EdgeS004G022082P02LogArgument_exact q11EdgeS004G022082P02AtanArgument_exact q11EdgeS004G022082P02LogValue_exact q11EdgeS004G022082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P02U = N3.frac (9002772954605417978269) (5813945009834792405000) := rfl
  have hBridge5 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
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
  have hInt17 : 0 < (5813945009834792405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5813945009834792404999 rfl
  have hInt18 : (0 : Int) * 5813945009834792405000 ≤ (9002772954605417978269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9002772954605417978269 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G022082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1162789001966958481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1162789001966958480 rfl
  have hInt22 : (0 : Int) * 1162789001966958481 ≤ (923949027390000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 923949027390000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G022082P02LogValue.lo = N3.frac (304644315857) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G022082P02LogValue.hi = N3.frac (304644315865) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (304644315857 : Int) * (549755813888 : Int) = (304644315857 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P02LogValue.lo) = N3.frac (304644315857) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (304644315865 : Int) * (549755813888 : Int) = (304644315865 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P02LogValue.hi) = N3.frac (304644315865) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G022082P02AtanValue.lo = N3.frac (602909828957) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G022082P02AtanValue.hi = N3.frac (301454914479) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((304644315857 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-245111498031 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P02LogValue.lo) - (1 : Rat)) = N3.frac (-245111498031) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3196250070781802463030295920640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9002772954605417978269 : Int) * (-245111498031 : Int) * (3196250070781802463030295920640000 : Int) = (-2206683165336305961162413994288339 : Int) * 5813945009834792405000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P02LogValue.lo) - (1 : Rat))) = N3.frac (-2206683165336305961162413994288339) (3196250070781802463030295920640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4994140735596566348484837376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (923949027390000000 : Int) * (602909828957 : Int) * (4994140735596566348484837376 : Int) = (4352015234911651626033046875 : Int) * 1162789001966958481 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G022082Y * q11EdgeS004G022082P02AtanValue.lo) = N3.frac (4352015234911651626033046875) (4994140735596566348484837376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3196250070781802463030295920640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4994140735596566348484837376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3196250070781802463030295920640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2206683165336305961162413994288339 : Int) * 4994140735596566348484837376 + (4352015234911651626033046875 : Int) * 3196250070781802463030295920640000) * (3196250070781802463030295920640000 : Int) = (578606585007151079498736005711661 : Int) * 3196250070781802463030295920640000 * 4994140735596566348484837376 := rfl
  have hBridge57 : ((q11EdgeS004G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P02AtanValue.lo)) = N3.frac (578606585007151079498736005711661) (3196250070781802463030295920640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((304644315865 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-245111498023 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P02LogValue.hi) - (1 : Rat)) = N3.frac (-245111498023) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3196250070781802463030295920640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9002772954605417978269 : Int) * (-245111498023 : Int) * (3196250070781802463030295920640000 : Int) = (-2206683165264283777525570650462187 : Int) * 5813945009834792405000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P02LogValue.hi) - (1 : Rat))) = N3.frac (-2206683165264283777525570650462187) (3196250070781802463030295920640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2497070367798283174242418688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (923949027390000000 : Int) * (301454914479 : Int) * (2497070367798283174242418688 : Int) = (2176007617459434988904765625 : Int) * 1162789001966958481 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G022082Y * q11EdgeS004G022082P02AtanValue.hi) = N3.frac (2176007617459434988904765625) (2497070367798283174242418688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3196250070781802463030295920640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2497070367798283174242418688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3196250070781802463030295920640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2206683165264283777525570650462187 : Int) * 2497070367798283174242418688 + (2176007617459434988904765625 : Int) * 3196250070781802463030295920640000) * (3196250070781802463030295920640000 : Int) = (578606585083793008272529349537813 : Int) * 3196250070781802463030295920640000 * 2497070367798283174242418688 := rfl
  have hBridge77 : ((q11EdgeS004G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P02AtanValue.hi)) = N3.frac (578606585083793008272529349537813) (3196250070781802463030295920640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3196250070781802463030295920640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (199040955505 : Int) * 3196250070781802463030295920640000 ≤ (578606585007151079498736005711661 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1791355412298269967439568291495936 rfl
  have hInt80 : (578606585007151079498736005711661 : Int) * 1099511627776 < ((199040955505 : Int)+1) * 3196250070781802463030295920640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1404894658483532495590727629144063 rfl
  have hBridge81 : (rdn ((q11EdgeS004G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P02AtanValue.lo))) = N3.frac (199040955505) 1099511627776 := root129_rdn_cert (199040955505 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3196250070781802463030295920640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((199040955532 : Int)-1) * 3196250070781802463030295920640000 < (578606585083793008272529349537813 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2957545433937177089178299833253887 rfl
  have hInt84 : (578606585083793008272529349537813 : Int) * 1099511627776 ≤ (199040955532 : Int) * 3196250070781802463030295920640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 238704636844625373851996087386112 rfl
  have hBridge85 : (rup ((q11EdgeS004G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P02AtanValue.hi))) = N3.frac (199040955532) 1099511627776 := root129_rup_cert (199040955532 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G022082P02.g.lo = N3.frac (199040955505) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (199040955505 : Int) * 1099511627776 = (199040955505 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P02AtanValue.lo))) = q11EdgeS004G022082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G022082P02.g.hi = N3.frac (49760238883) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (199040955532 : Int) * 274877906944 = (49760238883 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P02AtanValue.hi))) = q11EdgeS004G022082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G022082P02.l.lo = N3.frac (304644315857) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (304644315857 : Int) * 549755813888 = (304644315857 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P02LogValue.lo) = q11EdgeS004G022082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G022082P02.l.hi = N3.frac (304644315865) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (304644315865 : Int) * 549755813888 = (304644315865 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P02LogValue.hi) = q11EdgeS004G022082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G022082P02.a.lo = N3.frac (602909828957) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (602909828957 : Int) * 549755813888 = (602909828957 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G022082P02AtanValue.lo = q11EdgeS004G022082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G022082P02.a.hi = N3.frac (301454914479) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (301454914479 : Int) * 274877906944 = (301454914479 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G022082P02AtanValue.hi = q11EdgeS004G022082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G022082P02_exact : edge (q11EdgeS004G022082X - pinnedEdge 2) q11EdgeS004G022082Y = q11EdgeS004G022082P02 := by
  rw [q11EdgeS004G022082P02U_exact]
  exact q11EdgeS004G022082P02AtU_exact

end Li2Lean.P0.Q11Data
end
