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
def q11EdgeS004G022082P00U : Rat := ((10456259207064116079519 : Rat) / 5813945009834792405000)
def q11EdgeS004G022082P00LogArgument : Rat := ((130675401735686271797881186634518886731271361 : Rat) / 33801956577382884354898591649445684025000000)
def q11EdgeS004G022082P00AtanArgument : Rat := ((3485419735688038693173 : Rat) / 1539915045650000000000)
theorem q11EdgeS004G022082P00U_exact : q11EdgeS004G022082X - pinnedEdge 0 = q11EdgeS004G022082P00U := by
  have hBridge1 : q11EdgeS004G022082X = N3.frac (11909745459522814180769) (5813945009834792405000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11909745459522814180769 : Int) * 32 - (8 : Int) * 5813945009834792405000) * (5813945009834792405000 : Int) = (10456259207064116079519 : Int) * 5813945009834792405000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G022082X - pinnedEdge 0) = N3.frac (10456259207064116079519) (5813945009834792405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G022082P00U = N3.frac (10456259207064116079519) (5813945009834792405000) := rfl
  have hInt9 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10456259207064116079519 : Int) * 5813945009834792405000 = (10456259207064116079519 : Int) * 5813945009834792405000 := rfl
  have hBridge12 : (q11EdgeS004G022082X - pinnedEdge 0) = q11EdgeS004G022082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G022082P00LogArgument_exact : q11EdgeS004G022082P00U ^ 2 + q11EdgeS004G022082Y ^ 2 = q11EdgeS004G022082P00LogArgument := by
  have hBridge1 : q11EdgeS004G022082P00U = N3.frac (10456259207064116079519) (5813945009834792405000) := rfl
  have hInt2 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10456259207064116079519 : Int) * (10456259207064116079519 : Int) * (33801956577382884354898591649445684025000000 : Int) = (109333356605313097542578686634518886731271361 : Int) * 5813945009834792405000 * 5813945009834792405000 := rfl
  have hBridge6 : (q11EdgeS004G022082P00U * q11EdgeS004G022082P00U) = N3.frac (109333356605313097542578686634518886731271361) (33801956577382884354898591649445684025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P00U ^ 2) = (q11EdgeS004G022082P00U * q11EdgeS004G022082P00U) := pow_two q11EdgeS004G022082P00U
  have hBridge8 : (q11EdgeS004G022082P00U ^ 2) = N3.frac (109333356605313097542578686634518886731271361) (33801956577382884354898591649445684025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((109333356605313097542578686634518886731271361 : Int) * 1352078263095315374195943665977827361 + (853681805214926970212100000000000000 : Int) * 33801956577382884354898591649445684025000000) * (33801956577382884354898591649445684025000000 : Int) = (130675401735686271797881186634518886731271361 : Int) * 33801956577382884354898591649445684025000000 * 1352078263095315374195943665977827361 := rfl
  have hBridge21 : ((q11EdgeS004G022082P00U ^ 2) + (q11EdgeS004G022082Y ^ 2)) = N3.frac (130675401735686271797881186634518886731271361) (33801956577382884354898591649445684025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G022082P00LogArgument = N3.frac (130675401735686271797881186634518886731271361) (33801956577382884354898591649445684025000000) := rfl
  have hInt23 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (130675401735686271797881186634518886731271361 : Int) * 33801956577382884354898591649445684025000000 = (130675401735686271797881186634518886731271361 : Int) * 33801956577382884354898591649445684025000000 := rfl
  have hBridge26 : ((q11EdgeS004G022082P00U ^ 2) + (q11EdgeS004G022082Y ^ 2)) = q11EdgeS004G022082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G022082P00AtanArgument_exact : q11EdgeS004G022082P00U / q11EdgeS004G022082Y = q11EdgeS004G022082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G022082P00U = N3.frac (10456259207064116079519) (5813945009834792405000) := rfl
  have hBridge2 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1539915045650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923949027390000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10456259207064116079519 : Int) * 1162789001966958481 * (1539915045650000000000 : Int) = (3485419735688038693173 : Int) * 5813945009834792405000 * (923949027390000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G022082P00U / q11EdgeS004G022082Y) = N3.frac (3485419735688038693173) (1539915045650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G022082P00AtanArgument = N3.frac (3485419735688038693173) (1539915045650000000000) := rfl
  have hInt10 : (1539915045650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1539915045650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3485419735688038693173 : Int) * 1539915045650000000000 = (3485419735688038693173 : Int) * 1539915045650000000000 := rfl
  have hBridge13 : (q11EdgeS004G022082P00U / q11EdgeS004G022082Y) = q11EdgeS004G022082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G022082P00LogK : Int := 2
def q11EdgeS004G022082P00LogDown : Rat := ((1062653898035 : Rat) / 1099511627776)
def q11EdgeS004G022082P00LogUp : Rat := ((265663474509 : Rat) / 274877906944)
def q11EdgeS004G022082P00LogY : Rat := ((-36857729741 : Rat) / 2162165525811)
theorem q11EdgeS004G022082P00LogK_exact : logRed q11EdgeS004G022082P00LogArgument = q11EdgeS004G022082P00LogK := by
  have hBridge1 : q11EdgeS004G022082P00LogArgument = N3.frac (130675401735686271797881186634518886731271361) (33801956577382884354898591649445684025000000) := rfl
  have hInt2 : (33801956577382884354898591649445684025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (12201402247691439094569424907056282692082241 : Int) * 130675401735686271797881186634518886731271361 + (-47169551762652208878460041532890403317484892 : Int) * 33801956577382884354898591649445684025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G022082P00LogArgument.num = (130675401735686271797881186634518886731271361 : Int) ∧ q11EdgeS004G022082P00LogArgument.den = (33801956577382884354898591649445684025000000 : Nat) := N3.canonical hInt2 (12201402247691439094569424907056282692082241) (-47169551762652208878460041532890403317484892) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 130675401735686271797881186634518886731271361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (130675401735686271797881186634518886731271361 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 130675401735686271797881186634518886731271361 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (130675401735686271797881186634518886731271361 : Int) * 1 * (135207826309531537419594366597782736100000000 : Int) = (130675401735686271797881186634518886731271361 : Int) * 33801956577382884354898591649445684025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G022082P00LogArgument / pow2z (2 : Int)) = N3.frac (130675401735686271797881186634518886731271361) (135207826309531537419594366597782736100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (130675401735686271797881186634518886731271361 : Int) * 3 ≤ (4 : Int) * 135207826309531537419594366597782736100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148805100031067334284733906487574284206185917 rfl
  have hBridge42 : (q11EdgeS004G022082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (135207826309531537419594366597782736100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135207826309531537419594366597782736099999999 rfl
  have hInt45 : (2 : Int) * 135207826309531537419594366597782736100000000 ≤ (130675401735686271797881186634518886731271361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121610552587995740554454826707991187993814083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G022082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G022082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G022082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 130675401735686271797881186634518886731271361 : Int) - (Nat.log2 33801956577382884354898591649445684025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G022082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G022082P00LogDown_exact : rdn (q11EdgeS004G022082P00LogArgument / pow2z q11EdgeS004G022082P00LogK) = q11EdgeS004G022082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G022082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G022082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G022082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P00LogArgument = N3.frac (130675401735686271797881186634518886731271361) (33801956577382884354898591649445684025000000) := rfl
  have hInt10 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (135207826309531537419594366597782736100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130675401735686271797881186634518886731271361 : Int) * 1 * (135207826309531537419594366597782736100000000 : Int) = (130675401735686271797881186634518886731271361 : Int) * 33801956577382884354898591649445684025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P00LogArgument / pow2z q11EdgeS004G022082P00LogK) = N3.frac (130675401735686271797881186634518886731271361) (135207826309531537419594366597782736100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (135207826309531537419594366597782736100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1062653898035 : Int) * 135207826309531537419594366597782736100000000 ≤ (130675401735686271797881186634518886731271361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24231699246686530705690835822828451580923136 rfl
  have hInt18 : (130675401735686271797881186634518886731271361 : Int) * 1099511627776 < ((1062653898035 : Int)+1) * 135207826309531537419594366597782736100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110976127062845006713903530774954284519076863 rfl
  have hBridge19 : (rdn (q11EdgeS004G022082P00LogArgument / pow2z q11EdgeS004G022082P00LogK)) = N3.frac (1062653898035) 1099511627776 := root129_rdn_cert (1062653898035 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G022082P00LogDown = N3.frac (1062653898035) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1062653898035 : Int) * 1099511627776 = (1062653898035 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G022082P00LogArgument / pow2z q11EdgeS004G022082P00LogK)) = q11EdgeS004G022082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G022082P00LogUp_exact : rup (q11EdgeS004G022082P00LogArgument / pow2z q11EdgeS004G022082P00LogK) = q11EdgeS004G022082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G022082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G022082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G022082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P00LogArgument = N3.frac (130675401735686271797881186634518886731271361) (33801956577382884354898591649445684025000000) := rfl
  have hInt10 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (135207826309531537419594366597782736100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130675401735686271797881186634518886731271361 : Int) * 1 * (135207826309531537419594366597782736100000000 : Int) = (130675401735686271797881186634518886731271361 : Int) * 33801956577382884354898591649445684025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P00LogArgument / pow2z q11EdgeS004G022082P00LogK) = N3.frac (130675401735686271797881186634518886731271361) (135207826309531537419594366597782736100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (135207826309531537419594366597782736100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1062653898036 : Int)-1) * 135207826309531537419594366597782736100000000 < (130675401735686271797881186634518886731271361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24231699246686530705690835822828451580923135 rfl
  have hInt18 : (130675401735686271797881186634518886731271361 : Int) * 1099511627776 ≤ (1062653898036 : Int) * 135207826309531537419594366597782736100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110976127062845006713903530774954284519076864 rfl
  have hBridge19 : (rup (q11EdgeS004G022082P00LogArgument / pow2z q11EdgeS004G022082P00LogK)) = N3.frac (1062653898036) 1099511627776 := root129_rup_cert (1062653898036 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G022082P00LogUp = N3.frac (265663474509) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1062653898036 : Int) * 274877906944 = (265663474509 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G022082P00LogArgument / pow2z q11EdgeS004G022082P00LogK)) = q11EdgeS004G022082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G022082P00LogY_exact : logCoordinate q11EdgeS004G022082P00LogDown = q11EdgeS004G022082P00LogY := by
  have hBridge1 : q11EdgeS004G022082P00LogDown = N3.frac (1062653898035) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1062653898035 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-36857729741 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G022082P00LogDown - (1 : Rat)) = N3.frac (-36857729741) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1062653898035 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2162165525811 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G022082P00LogDown + (1 : Rat)) = N3.frac (2162165525811) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2162165525811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2162165525811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-36857729741 : Int) * 1099511627776 * (2162165525811 : Int) = (-36857729741 : Int) * 1099511627776 * (2162165525811 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G022082P00LogDown - (1 : Rat)) / (q11EdgeS004G022082P00LogDown + (1 : Rat))) = N3.frac (-36857729741) (2162165525811) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G022082P00LogDown = ((q11EdgeS004G022082P00LogDown - (1 : Rat)) / (q11EdgeS004G022082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G022082P00LogDown = N3.frac (-36857729741) (2162165525811) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G022082P00LogY = N3.frac (-36857729741) (2162165525811) := rfl
  have hInt23 : (2162165525811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2162165525811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-36857729741 : Int) * 2162165525811 = (-36857729741 : Int) * 2162165525811 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G022082P00LogDown = q11EdgeS004G022082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G022082P00LogH0 : Rat := ((122827085657564854172888894484768910695902877913215020911794290446011015834076838598056594102050206716199605753868976675350836 : Rat) / 122815187332341759577324290399525157813197303097252899501467267512474965305992231444063658357132815947909466039414789147643055)
def q11EdgeS004G022082P00LogH1 : Rat := ((8758478597235345031200885665806189001578031535740265455596031403310774507627595271862397271414504701 : Rat) / 26270854426760860274275614609365509775705400226553515747022695580003069332951814892810341769956530455)
def q11EdgeS004G022082P00LogH2 : Rat := ((1124129826847506343042654321687155981533149008803008813010465185389210002336 : Rat) / 5619482470392460472827856809403641340369128567027250382377694586404923649855)
def q11EdgeS004G022082P00LogH3 : Rat := ((240462084804133669010132392517657696091959411617831 : Rat) / 1682854155060628163158689019228052278050121035065757)
def q11EdgeS004G022082P00LogH4 : Rat := ((5715198200137342726958740 : Rat) / 51424557371061139179284931)
def q11EdgeS004G022082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G022082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G022082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G022082P00LogP1 : Rat := ((1358492241660595927081 : Rat) / 4674959761005558107207721)
def q11EdgeS004G022082P00LogP2 : Rat := ((1845501170652030964187867535918005869180561 : Rat) / 21855248767021144976086870379585094520131442013841)
def q11EdgeS004G022082P00LogP3 : Rat := ((2507099022306331532496916097923602450616431300079332899578672441 : Rat) / 102172408552590190415051941989157115279438701218677279679594447025544066361)
def q11EdgeS004G022082P00LogP4 : Rat := ((3405874570878016714995019652943153908412322728243561383141311705824227276457620274721 : Rat) / 477651898668379277714102083806645632285552731391882104491321737818237624235487543505642577635573281)
def q11EdgeS004G022082P00LogP5 : Rat := ((4626854180606897134459809048170536560580762681426536594673322813590052715227592073454736290747380903619401 : Rat) / 2233003406042577446860441643627730142058132783586416354572132136590453914654404208073884697402414835416535746171177984502601)
def q11EdgeS004G022082P00LogP6 : Rat := ((6285545507649363455155398142042549032666240342806358818677281373303572378799974600196793787356555619115166325966734711972898481 : Rat) / 10439201069437405089124671259160347856450421077014097758886864656319943628955654111755405999525602991360882934311126402792843744122694060255171782321)
theorem q11EdgeS004G022082P00LogH6_exact : hsum (q11EdgeS004G022082P00LogY ^ 2) 6 0 = q11EdgeS004G022082P00LogH6 := by
  have hBridge1 : q11EdgeS004G022082P00LogY = N3.frac (-36857729741) (2162165525811) := rfl
  have hInt2 : (2162165525811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2162165525811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4674959761005558107207721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-36857729741 : Int) * (-36857729741 : Int) * (4674959761005558107207721 : Int) = (1358492241660595927081 : Int) * 2162165525811 * 2162165525811 := rfl
  have hBridge6 : (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogY) = N3.frac (1358492241660595927081) (4674959761005558107207721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P00LogY ^ 2) = (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogY) := pow_two q11EdgeS004G022082P00LogY
  have hBridge8 : (q11EdgeS004G022082P00LogY ^ 2) = N3.frac (1358492241660595927081) (4674959761005558107207721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G022082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G022082P00LogH5_exact : hsum (q11EdgeS004G022082P00LogY ^ 2) 5 1 = q11EdgeS004G022082P00LogH5 := by
  have hBridge1 : q11EdgeS004G022082P00LogY = N3.frac (-36857729741) (2162165525811) := rfl
  have hInt2 : (2162165525811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2162165525811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4674959761005558107207721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-36857729741 : Int) * (-36857729741 : Int) * (4674959761005558107207721 : Int) = (1358492241660595927081 : Int) * 2162165525811 * 2162165525811 := rfl
  have hBridge6 : (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogY) = N3.frac (1358492241660595927081) (4674959761005558107207721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P00LogY ^ 2) = (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogY) := pow_two q11EdgeS004G022082P00LogY
  have hBridge8 : (q11EdgeS004G022082P00LogY ^ 2) = N3.frac (1358492241660595927081) (4674959761005558107207721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4674959761005558107207721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1358492241660595927081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4674959761005558107207721 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G022082P00LogY ^ 2) * q11EdgeS004G022082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G022082P00LogY ^ 2) * q11EdgeS004G022082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G022082P00LogY ^ 2) * q11EdgeS004G022082P00LogH6)) = q11EdgeS004G022082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P00LogY ^ 2) 5 0 q11EdgeS004G022082P00LogH6 q11EdgeS004G022082P00LogH5 q11EdgeS004G022082P00LogH6_exact hBridge32
theorem q11EdgeS004G022082P00LogH4_exact : hsum (q11EdgeS004G022082P00LogY ^ 2) 4 2 = q11EdgeS004G022082P00LogH4 := by
  have hBridge1 : q11EdgeS004G022082P00LogY = N3.frac (-36857729741) (2162165525811) := rfl
  have hInt2 : (2162165525811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2162165525811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4674959761005558107207721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-36857729741 : Int) * (-36857729741 : Int) * (4674959761005558107207721 : Int) = (1358492241660595927081 : Int) * 2162165525811 * 2162165525811 := rfl
  have hBridge6 : (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogY) = N3.frac (1358492241660595927081) (4674959761005558107207721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P00LogY ^ 2) = (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogY) := pow_two q11EdgeS004G022082P00LogY
  have hBridge8 : (q11EdgeS004G022082P00LogY ^ 2) = N3.frac (1358492241660595927081) (4674959761005558107207721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P00LogH4 = N3.frac (5715198200137342726958740) (51424557371061139179284931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4674959761005558107207721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51424557371061139179284931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1358492241660595927081 : Int) * (1 : Int) * (51424557371061139179284931 : Int) = (1358492241660595927081 : Int) * 4674959761005558107207721 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G022082P00LogY ^ 2) * q11EdgeS004G022082P00LogH5) = N3.frac (1358492241660595927081) (51424557371061139179284931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51424557371061139179284931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51424557371061139179284931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51424557371061139179284931 + (1358492241660595927081 : Int) * 9) * (51424557371061139179284931 : Int) = (5715198200137342726958740 : Int) * 9 * 51424557371061139179284931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G022082P00LogY ^ 2) * q11EdgeS004G022082P00LogH5)) = N3.frac (5715198200137342726958740) (51424557371061139179284931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51424557371061139179284931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51424557371061139179284931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5715198200137342726958740 : Int) * 51424557371061139179284931 = (5715198200137342726958740 : Int) * 51424557371061139179284931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G022082P00LogY ^ 2) * q11EdgeS004G022082P00LogH5)) = q11EdgeS004G022082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P00LogY ^ 2) 4 1 q11EdgeS004G022082P00LogH5 q11EdgeS004G022082P00LogH4 q11EdgeS004G022082P00LogH5_exact hBridge32
theorem q11EdgeS004G022082P00LogH3_exact : hsum (q11EdgeS004G022082P00LogY ^ 2) 3 3 = q11EdgeS004G022082P00LogH3 := by
  have hBridge1 : q11EdgeS004G022082P00LogY = N3.frac (-36857729741) (2162165525811) := rfl
  have hInt2 : (2162165525811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2162165525811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4674959761005558107207721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-36857729741 : Int) * (-36857729741 : Int) * (4674959761005558107207721 : Int) = (1358492241660595927081 : Int) * 2162165525811 * 2162165525811 := rfl
  have hBridge6 : (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogY) = N3.frac (1358492241660595927081) (4674959761005558107207721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P00LogY ^ 2) = (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogY) := pow_two q11EdgeS004G022082P00LogY
  have hBridge8 : (q11EdgeS004G022082P00LogY ^ 2) = N3.frac (1358492241660595927081) (4674959761005558107207721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P00LogH3 = N3.frac (240462084804133669010132392517657696091959411617831) (1682854155060628163158689019228052278050121035065757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P00LogH4 = N3.frac (5715198200137342726958740) (51424557371061139179284931) := rfl
  have hInt19 : (4674959761005558107207721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51424557371061139179284931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (240407736437232594736955574175436039721445862152251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1358492241660595927081 : Int) * (5715198200137342726958740 : Int) * (240407736437232594736955574175436039721445862152251 : Int) = (7764052414439181882402620317379481501935637940 : Int) * 4674959761005558107207721 * 51424557371061139179284931 := rfl
  have hBridge23 : ((q11EdgeS004G022082P00LogY ^ 2) * q11EdgeS004G022082P00LogH4) = N3.frac (7764052414439181882402620317379481501935637940) (240407736437232594736955574175436039721445862152251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (240407736437232594736955574175436039721445862152251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1682854155060628163158689019228052278050121035065757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 240407736437232594736955574175436039721445862152251 + (7764052414439181882402620317379481501935637940 : Int) * 7) * (1682854155060628163158689019228052278050121035065757 : Int) = (240462084804133669010132392517657696091959411617831 : Int) * 7 * 240407736437232594736955574175436039721445862152251 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G022082P00LogY ^ 2) * q11EdgeS004G022082P00LogH4)) = N3.frac (240462084804133669010132392517657696091959411617831) (1682854155060628163158689019228052278050121035065757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1682854155060628163158689019228052278050121035065757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1682854155060628163158689019228052278050121035065757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (240462084804133669010132392517657696091959411617831 : Int) * 1682854155060628163158689019228052278050121035065757 = (240462084804133669010132392517657696091959411617831 : Int) * 1682854155060628163158689019228052278050121035065757 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G022082P00LogY ^ 2) * q11EdgeS004G022082P00LogH4)) = q11EdgeS004G022082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P00LogY ^ 2) 3 2 q11EdgeS004G022082P00LogH4 q11EdgeS004G022082P00LogH3 q11EdgeS004G022082P00LogH4_exact hBridge32
theorem q11EdgeS004G022082P00LogH2_exact : hsum (q11EdgeS004G022082P00LogY ^ 2) 2 4 = q11EdgeS004G022082P00LogH2 := by
  have hBridge1 : q11EdgeS004G022082P00LogY = N3.frac (-36857729741) (2162165525811) := rfl
  have hInt2 : (2162165525811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2162165525811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4674959761005558107207721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-36857729741 : Int) * (-36857729741 : Int) * (4674959761005558107207721 : Int) = (1358492241660595927081 : Int) * 2162165525811 * 2162165525811 := rfl
  have hBridge6 : (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogY) = N3.frac (1358492241660595927081) (4674959761005558107207721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P00LogY ^ 2) = (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogY) := pow_two q11EdgeS004G022082P00LogY
  have hBridge8 : (q11EdgeS004G022082P00LogY ^ 2) = N3.frac (1358492241660595927081) (4674959761005558107207721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P00LogH2 = N3.frac (1124129826847506343042654321687155981533149008803008813010465185389210002336) (5619482470392460472827856809403641340369128567027250382377694586404923649855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P00LogH3 = N3.frac (240462084804133669010132392517657696091959411617831) (1682854155060628163158689019228052278050121035065757) := rfl
  have hInt19 : (4674959761005558107207721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1682854155060628163158689019228052278050121035065757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1123896494078492094565571361880728268073825713405450076475538917280984729971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1358492241660595927081 : Int) * (240462084804133669010132392517657696091959411617831 : Int) * (1123896494078492094565571361880728268073825713405450076475538917280984729971 : Int) = (46666553802849695416591961285542691864659079511747306985253621645054473 : Int) * 4674959761005558107207721 * 1682854155060628163158689019228052278050121035065757 := rfl
  have hBridge23 : ((q11EdgeS004G022082P00LogY ^ 2) * q11EdgeS004G022082P00LogH3) = N3.frac (46666553802849695416591961285542691864659079511747306985253621645054473) (1123896494078492094565571361880728268073825713405450076475538917280984729971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1123896494078492094565571361880728268073825713405450076475538917280984729971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5619482470392460472827856809403641340369128567027250382377694586404923649855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1123896494078492094565571361880728268073825713405450076475538917280984729971 + (46666553802849695416591961285542691864659079511747306985253621645054473 : Int) * 5) * (5619482470392460472827856809403641340369128567027250382377694586404923649855 : Int) = (1124129826847506343042654321687155981533149008803008813010465185389210002336 : Int) * 5 * 1123896494078492094565571361880728268073825713405450076475538917280984729971 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G022082P00LogY ^ 2) * q11EdgeS004G022082P00LogH3)) = N3.frac (1124129826847506343042654321687155981533149008803008813010465185389210002336) (5619482470392460472827856809403641340369128567027250382377694586404923649855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5619482470392460472827856809403641340369128567027250382377694586404923649855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5619482470392460472827856809403641340369128567027250382377694586404923649855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1124129826847506343042654321687155981533149008803008813010465185389210002336 : Int) * 5619482470392460472827856809403641340369128567027250382377694586404923649855 = (1124129826847506343042654321687155981533149008803008813010465185389210002336 : Int) * 5619482470392460472827856809403641340369128567027250382377694586404923649855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G022082P00LogY ^ 2) * q11EdgeS004G022082P00LogH3)) = q11EdgeS004G022082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P00LogY ^ 2) 2 3 q11EdgeS004G022082P00LogH3 q11EdgeS004G022082P00LogH2 q11EdgeS004G022082P00LogH3_exact hBridge32
theorem q11EdgeS004G022082P00LogH1_exact : hsum (q11EdgeS004G022082P00LogY ^ 2) 1 5 = q11EdgeS004G022082P00LogH1 := by
  have hBridge1 : q11EdgeS004G022082P00LogY = N3.frac (-36857729741) (2162165525811) := rfl
  have hInt2 : (2162165525811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2162165525811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4674959761005558107207721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-36857729741 : Int) * (-36857729741 : Int) * (4674959761005558107207721 : Int) = (1358492241660595927081 : Int) * 2162165525811 * 2162165525811 := rfl
  have hBridge6 : (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogY) = N3.frac (1358492241660595927081) (4674959761005558107207721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P00LogY ^ 2) = (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogY) := pow_two q11EdgeS004G022082P00LogY
  have hBridge8 : (q11EdgeS004G022082P00LogY ^ 2) = N3.frac (1358492241660595927081) (4674959761005558107207721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P00LogH1 = N3.frac (8758478597235345031200885665806189001578031535740265455596031403310774507627595271862397271414504701) (26270854426760860274275614609365509775705400226553515747022695580003069332951814892810341769956530455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P00LogH2 = N3.frac (1124129826847506343042654321687155981533149008803008813010465185389210002336) (5619482470392460472827856809403641340369128567027250382377694586404923649855) := rfl
  have hInt19 : (4674959761005558107207721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5619482470392460472827856809403641340369128567027250382377694586404923649855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26270854426760860274275614609365509775705400226553515747022695580003069332951814892810341769956530455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1358492241660595927081 : Int) * (1124129826847506343042654321687155981533149008803008813010465185389210002336 : Int) * (26270854426760860274275614609365509775705400226553515747022695580003069332951814892810341769956530455 : Int) = (1527121648391606442347462684352409676231460222426873255132876643084729976990307592283348095661216 : Int) * 4674959761005558107207721 * 5619482470392460472827856809403641340369128567027250382377694586404923649855 := rfl
  have hBridge23 : ((q11EdgeS004G022082P00LogY ^ 2) * q11EdgeS004G022082P00LogH2) = N3.frac (1527121648391606442347462684352409676231460222426873255132876643084729976990307592283348095661216) (26270854426760860274275614609365509775705400226553515747022695580003069332951814892810341769956530455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26270854426760860274275614609365509775705400226553515747022695580003069332951814892810341769956530455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26270854426760860274275614609365509775705400226553515747022695580003069332951814892810341769956530455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26270854426760860274275614609365509775705400226553515747022695580003069332951814892810341769956530455 + (1527121648391606442347462684352409676231460222426873255132876643084729976990307592283348095661216 : Int) * 3) * (26270854426760860274275614609365509775705400226553515747022695580003069332951814892810341769956530455 : Int) = (8758478597235345031200885665806189001578031535740265455596031403310774507627595271862397271414504701 : Int) * 3 * 26270854426760860274275614609365509775705400226553515747022695580003069332951814892810341769956530455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G022082P00LogY ^ 2) * q11EdgeS004G022082P00LogH2)) = N3.frac (8758478597235345031200885665806189001578031535740265455596031403310774507627595271862397271414504701) (26270854426760860274275614609365509775705400226553515747022695580003069332951814892810341769956530455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26270854426760860274275614609365509775705400226553515747022695580003069332951814892810341769956530455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26270854426760860274275614609365509775705400226553515747022695580003069332951814892810341769956530455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8758478597235345031200885665806189001578031535740265455596031403310774507627595271862397271414504701 : Int) * 26270854426760860274275614609365509775705400226553515747022695580003069332951814892810341769956530455 = (8758478597235345031200885665806189001578031535740265455596031403310774507627595271862397271414504701 : Int) * 26270854426760860274275614609365509775705400226553515747022695580003069332951814892810341769956530455 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G022082P00LogY ^ 2) * q11EdgeS004G022082P00LogH2)) = q11EdgeS004G022082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P00LogY ^ 2) 1 4 q11EdgeS004G022082P00LogH2 q11EdgeS004G022082P00LogH1 q11EdgeS004G022082P00LogH2_exact hBridge32
theorem q11EdgeS004G022082P00LogH0_exact : hsum (q11EdgeS004G022082P00LogY ^ 2) 0 6 = q11EdgeS004G022082P00LogH0 := by
  have hBridge1 : q11EdgeS004G022082P00LogY = N3.frac (-36857729741) (2162165525811) := rfl
  have hInt2 : (2162165525811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2162165525811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4674959761005558107207721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-36857729741 : Int) * (-36857729741 : Int) * (4674959761005558107207721 : Int) = (1358492241660595927081 : Int) * 2162165525811 * 2162165525811 := rfl
  have hBridge6 : (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogY) = N3.frac (1358492241660595927081) (4674959761005558107207721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P00LogY ^ 2) = (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogY) := pow_two q11EdgeS004G022082P00LogY
  have hBridge8 : (q11EdgeS004G022082P00LogY ^ 2) = N3.frac (1358492241660595927081) (4674959761005558107207721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P00LogH0 = N3.frac (122827085657564854172888894484768910695902877913215020911794290446011015834076838598056594102050206716199605753868976675350836) (122815187332341759577324290399525157813197303097252899501467267512474965305992231444063658357132815947909466039414789147643055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P00LogH1 = N3.frac (8758478597235345031200885665806189001578031535740265455596031403310774507627595271862397271414504701) (26270854426760860274275614609365509775705400226553515747022695580003069332951814892810341769956530455) := rfl
  have hInt19 : (4674959761005558107207721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26270854426760860274275614609365509775705400226553515747022695580003069332951814892810341769956530455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (122815187332341759577324290399525157813197303097252899501467267512474965305992231444063658357132815947909466039414789147643055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1358492241660595927081 : Int) * (8758478597235345031200885665806189001578031535740265455596031403310774507627595271862397271414504701 : Int) * (122815187332341759577324290399525157813197303097252899501467267512474965305992231444063658357132815947909466039414789147643055 : Int) = (11898325223094595564604085243752882705574815962121410327022933536050528084607153992935744917390768290139714454187527707781 : Int) * 4674959761005558107207721 * 26270854426760860274275614609365509775705400226553515747022695580003069332951814892810341769956530455 := rfl
  have hBridge23 : ((q11EdgeS004G022082P00LogY ^ 2) * q11EdgeS004G022082P00LogH1) = N3.frac (11898325223094595564604085243752882705574815962121410327022933536050528084607153992935744917390768290139714454187527707781) (122815187332341759577324290399525157813197303097252899501467267512474965305992231444063658357132815947909466039414789147643055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (122815187332341759577324290399525157813197303097252899501467267512474965305992231444063658357132815947909466039414789147643055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (122815187332341759577324290399525157813197303097252899501467267512474965305992231444063658357132815947909466039414789147643055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 122815187332341759577324290399525157813197303097252899501467267512474965305992231444063658357132815947909466039414789147643055 + (11898325223094595564604085243752882705574815962121410327022933536050528084607153992935744917390768290139714454187527707781 : Int) * 1) * (122815187332341759577324290399525157813197303097252899501467267512474965305992231444063658357132815947909466039414789147643055 : Int) = (122827085657564854172888894484768910695902877913215020911794290446011015834076838598056594102050206716199605753868976675350836 : Int) * 1 * 122815187332341759577324290399525157813197303097252899501467267512474965305992231444063658357132815947909466039414789147643055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G022082P00LogY ^ 2) * q11EdgeS004G022082P00LogH1)) = N3.frac (122827085657564854172888894484768910695902877913215020911794290446011015834076838598056594102050206716199605753868976675350836) (122815187332341759577324290399525157813197303097252899501467267512474965305992231444063658357132815947909466039414789147643055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (122815187332341759577324290399525157813197303097252899501467267512474965305992231444063658357132815947909466039414789147643055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (122815187332341759577324290399525157813197303097252899501467267512474965305992231444063658357132815947909466039414789147643055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (122827085657564854172888894484768910695902877913215020911794290446011015834076838598056594102050206716199605753868976675350836 : Int) * 122815187332341759577324290399525157813197303097252899501467267512474965305992231444063658357132815947909466039414789147643055 = (122827085657564854172888894484768910695902877913215020911794290446011015834076838598056594102050206716199605753868976675350836 : Int) * 122815187332341759577324290399525157813197303097252899501467267512474965305992231444063658357132815947909466039414789147643055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G022082P00LogY ^ 2) * q11EdgeS004G022082P00LogH1)) = q11EdgeS004G022082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P00LogY ^ 2) 0 5 q11EdgeS004G022082P00LogH1 q11EdgeS004G022082P00LogH0 q11EdgeS004G022082P00LogH1_exact hBridge32
theorem q11EdgeS004G022082P00LogP0_exact : (q11EdgeS004G022082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G022082P00LogP0 := by
  have hBridge1 : q11EdgeS004G022082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G022082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G022082P00LogP1_exact : (q11EdgeS004G022082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G022082P00LogP1 := by
  have hBridge1 : q11EdgeS004G022082P00LogP1 = N3.frac (1358492241660595927081) (4674959761005558107207721) := rfl
  have hBridge2 : q11EdgeS004G022082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G022082P00LogY = N3.frac (-36857729741) (2162165525811) := rfl
  have hInt4 : (2162165525811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2162165525811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4674959761005558107207721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-36857729741 : Int) * (-36857729741 : Int) * (4674959761005558107207721 : Int) = (1358492241660595927081 : Int) * 2162165525811 * 2162165525811 := rfl
  have hBridge8 : (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogY) = N3.frac (1358492241660595927081) (4674959761005558107207721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P00LogY ^ 2) = (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogY) := pow_two q11EdgeS004G022082P00LogY
  have hBridge10 : (q11EdgeS004G022082P00LogY ^ 2) = N3.frac (1358492241660595927081) (4674959761005558107207721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4674959761005558107207721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4674959761005558107207721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1358492241660595927081 : Int) * (4674959761005558107207721 : Int) = (1358492241660595927081 : Int) * 1 * 4674959761005558107207721 := rfl
  have hBridge15 : (q11EdgeS004G022082P00LogP0 * (q11EdgeS004G022082P00LogY ^ 2)) = N3.frac (1358492241660595927081) (4674959761005558107207721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4674959761005558107207721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4674959761005558107207721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1358492241660595927081 : Int) * 4674959761005558107207721 = (1358492241660595927081 : Int) * 4674959761005558107207721 := rfl
  have hBridge19 : (q11EdgeS004G022082P00LogP0 * (q11EdgeS004G022082P00LogY ^ 2)) = q11EdgeS004G022082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P00LogY ^ 2) 0 q11EdgeS004G022082P00LogP0 q11EdgeS004G022082P00LogP1 q11EdgeS004G022082P00LogP0_exact hBridge19
theorem q11EdgeS004G022082P00LogP2_exact : (q11EdgeS004G022082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G022082P00LogP2 := by
  have hBridge1 : q11EdgeS004G022082P00LogP2 = N3.frac (1845501170652030964187867535918005869180561) (21855248767021144976086870379585094520131442013841) := rfl
  have hBridge2 : q11EdgeS004G022082P00LogP1 = N3.frac (1358492241660595927081) (4674959761005558107207721) := rfl
  have hBridge3 : q11EdgeS004G022082P00LogY = N3.frac (-36857729741) (2162165525811) := rfl
  have hInt4 : (2162165525811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2162165525811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4674959761005558107207721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-36857729741 : Int) * (-36857729741 : Int) * (4674959761005558107207721 : Int) = (1358492241660595927081 : Int) * 2162165525811 * 2162165525811 := rfl
  have hBridge8 : (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogY) = N3.frac (1358492241660595927081) (4674959761005558107207721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P00LogY ^ 2) = (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogY) := pow_two q11EdgeS004G022082P00LogY
  have hBridge10 : (q11EdgeS004G022082P00LogY ^ 2) = N3.frac (1358492241660595927081) (4674959761005558107207721) := hBridge9.trans hBridge8
  have hInt11 : (4674959761005558107207721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4674959761005558107207721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21855248767021144976086870379585094520131442013841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1358492241660595927081 : Int) * (1358492241660595927081 : Int) * (21855248767021144976086870379585094520131442013841 : Int) = (1845501170652030964187867535918005869180561 : Int) * 4674959761005558107207721 * 4674959761005558107207721 := rfl
  have hBridge15 : (q11EdgeS004G022082P00LogP1 * (q11EdgeS004G022082P00LogY ^ 2)) = N3.frac (1845501170652030964187867535918005869180561) (21855248767021144976086870379585094520131442013841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21855248767021144976086870379585094520131442013841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21855248767021144976086870379585094520131442013841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1845501170652030964187867535918005869180561 : Int) * 21855248767021144976086870379585094520131442013841 = (1845501170652030964187867535918005869180561 : Int) * 21855248767021144976086870379585094520131442013841 := rfl
  have hBridge19 : (q11EdgeS004G022082P00LogP1 * (q11EdgeS004G022082P00LogY ^ 2)) = q11EdgeS004G022082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P00LogY ^ 2) 1 q11EdgeS004G022082P00LogP1 q11EdgeS004G022082P00LogP2 q11EdgeS004G022082P00LogP1_exact hBridge19
theorem q11EdgeS004G022082P00LogP3_exact : (q11EdgeS004G022082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G022082P00LogP3 := by
  have hBridge1 : q11EdgeS004G022082P00LogP3 = N3.frac (2507099022306331532496916097923602450616431300079332899578672441) (102172408552590190415051941989157115279438701218677279679594447025544066361) := rfl
  have hBridge2 : q11EdgeS004G022082P00LogP2 = N3.frac (1845501170652030964187867535918005869180561) (21855248767021144976086870379585094520131442013841) := rfl
  have hBridge3 : q11EdgeS004G022082P00LogY = N3.frac (-36857729741) (2162165525811) := rfl
  have hInt4 : (2162165525811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2162165525811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4674959761005558107207721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-36857729741 : Int) * (-36857729741 : Int) * (4674959761005558107207721 : Int) = (1358492241660595927081 : Int) * 2162165525811 * 2162165525811 := rfl
  have hBridge8 : (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogY) = N3.frac (1358492241660595927081) (4674959761005558107207721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P00LogY ^ 2) = (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogY) := pow_two q11EdgeS004G022082P00LogY
  have hBridge10 : (q11EdgeS004G022082P00LogY ^ 2) = N3.frac (1358492241660595927081) (4674959761005558107207721) := hBridge9.trans hBridge8
  have hInt11 : (21855248767021144976086870379585094520131442013841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4674959761005558107207721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (102172408552590190415051941989157115279438701218677279679594447025544066361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1845501170652030964187867535918005869180561 : Int) * (1358492241660595927081 : Int) * (102172408552590190415051941989157115279438701218677279679594447025544066361 : Int) = (2507099022306331532496916097923602450616431300079332899578672441 : Int) * 21855248767021144976086870379585094520131442013841 * 4674959761005558107207721 := rfl
  have hBridge15 : (q11EdgeS004G022082P00LogP2 * (q11EdgeS004G022082P00LogY ^ 2)) = N3.frac (2507099022306331532496916097923602450616431300079332899578672441) (102172408552590190415051941989157115279438701218677279679594447025544066361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (102172408552590190415051941989157115279438701218677279679594447025544066361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (102172408552590190415051941989157115279438701218677279679594447025544066361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2507099022306331532496916097923602450616431300079332899578672441 : Int) * 102172408552590190415051941989157115279438701218677279679594447025544066361 = (2507099022306331532496916097923602450616431300079332899578672441 : Int) * 102172408552590190415051941989157115279438701218677279679594447025544066361 := rfl
  have hBridge19 : (q11EdgeS004G022082P00LogP2 * (q11EdgeS004G022082P00LogY ^ 2)) = q11EdgeS004G022082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P00LogY ^ 2) 2 q11EdgeS004G022082P00LogP2 q11EdgeS004G022082P00LogP3 q11EdgeS004G022082P00LogP2_exact hBridge19
theorem q11EdgeS004G022082P00LogP4_exact : (q11EdgeS004G022082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G022082P00LogP4 := by
  have hBridge1 : q11EdgeS004G022082P00LogP4 = N3.frac (3405874570878016714995019652943153908412322728243561383141311705824227276457620274721) (477651898668379277714102083806645632285552731391882104491321737818237624235487543505642577635573281) := rfl
  have hBridge2 : q11EdgeS004G022082P00LogP3 = N3.frac (2507099022306331532496916097923602450616431300079332899578672441) (102172408552590190415051941989157115279438701218677279679594447025544066361) := rfl
  have hBridge3 : q11EdgeS004G022082P00LogY = N3.frac (-36857729741) (2162165525811) := rfl
  have hInt4 : (2162165525811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2162165525811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4674959761005558107207721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-36857729741 : Int) * (-36857729741 : Int) * (4674959761005558107207721 : Int) = (1358492241660595927081 : Int) * 2162165525811 * 2162165525811 := rfl
  have hBridge8 : (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogY) = N3.frac (1358492241660595927081) (4674959761005558107207721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P00LogY ^ 2) = (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogY) := pow_two q11EdgeS004G022082P00LogY
  have hBridge10 : (q11EdgeS004G022082P00LogY ^ 2) = N3.frac (1358492241660595927081) (4674959761005558107207721) := hBridge9.trans hBridge8
  have hInt11 : (102172408552590190415051941989157115279438701218677279679594447025544066361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4674959761005558107207721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (477651898668379277714102083806645632285552731391882104491321737818237624235487543505642577635573281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2507099022306331532496916097923602450616431300079332899578672441 : Int) * (1358492241660595927081 : Int) * (477651898668379277714102083806645632285552731391882104491321737818237624235487543505642577635573281 : Int) = (3405874570878016714995019652943153908412322728243561383141311705824227276457620274721 : Int) * 102172408552590190415051941989157115279438701218677279679594447025544066361 * 4674959761005558107207721 := rfl
  have hBridge15 : (q11EdgeS004G022082P00LogP3 * (q11EdgeS004G022082P00LogY ^ 2)) = N3.frac (3405874570878016714995019652943153908412322728243561383141311705824227276457620274721) (477651898668379277714102083806645632285552731391882104491321737818237624235487543505642577635573281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (477651898668379277714102083806645632285552731391882104491321737818237624235487543505642577635573281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (477651898668379277714102083806645632285552731391882104491321737818237624235487543505642577635573281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3405874570878016714995019652943153908412322728243561383141311705824227276457620274721 : Int) * 477651898668379277714102083806645632285552731391882104491321737818237624235487543505642577635573281 = (3405874570878016714995019652943153908412322728243561383141311705824227276457620274721 : Int) * 477651898668379277714102083806645632285552731391882104491321737818237624235487543505642577635573281 := rfl
  have hBridge19 : (q11EdgeS004G022082P00LogP3 * (q11EdgeS004G022082P00LogY ^ 2)) = q11EdgeS004G022082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P00LogY ^ 2) 3 q11EdgeS004G022082P00LogP3 q11EdgeS004G022082P00LogP4 q11EdgeS004G022082P00LogP3_exact hBridge19
theorem q11EdgeS004G022082P00LogP5_exact : (q11EdgeS004G022082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G022082P00LogP5 := by
  have hBridge1 : q11EdgeS004G022082P00LogP5 = N3.frac (4626854180606897134459809048170536560580762681426536594673322813590052715227592073454736290747380903619401) (2233003406042577446860441643627730142058132783586416354572132136590453914654404208073884697402414835416535746171177984502601) := rfl
  have hBridge2 : q11EdgeS004G022082P00LogP4 = N3.frac (3405874570878016714995019652943153908412322728243561383141311705824227276457620274721) (477651898668379277714102083806645632285552731391882104491321737818237624235487543505642577635573281) := rfl
  have hBridge3 : q11EdgeS004G022082P00LogY = N3.frac (-36857729741) (2162165525811) := rfl
  have hInt4 : (2162165525811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2162165525811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4674959761005558107207721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-36857729741 : Int) * (-36857729741 : Int) * (4674959761005558107207721 : Int) = (1358492241660595927081 : Int) * 2162165525811 * 2162165525811 := rfl
  have hBridge8 : (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogY) = N3.frac (1358492241660595927081) (4674959761005558107207721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P00LogY ^ 2) = (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogY) := pow_two q11EdgeS004G022082P00LogY
  have hBridge10 : (q11EdgeS004G022082P00LogY ^ 2) = N3.frac (1358492241660595927081) (4674959761005558107207721) := hBridge9.trans hBridge8
  have hInt11 : (477651898668379277714102083806645632285552731391882104491321737818237624235487543505642577635573281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4674959761005558107207721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2233003406042577446860441643627730142058132783586416354572132136590453914654404208073884697402414835416535746171177984502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3405874570878016714995019652943153908412322728243561383141311705824227276457620274721 : Int) * (1358492241660595927081 : Int) * (2233003406042577446860441643627730142058132783586416354572132136590453914654404208073884697402414835416535746171177984502601 : Int) = (4626854180606897134459809048170536560580762681426536594673322813590052715227592073454736290747380903619401 : Int) * 477651898668379277714102083806645632285552731391882104491321737818237624235487543505642577635573281 * 4674959761005558107207721 := rfl
  have hBridge15 : (q11EdgeS004G022082P00LogP4 * (q11EdgeS004G022082P00LogY ^ 2)) = N3.frac (4626854180606897134459809048170536560580762681426536594673322813590052715227592073454736290747380903619401) (2233003406042577446860441643627730142058132783586416354572132136590453914654404208073884697402414835416535746171177984502601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2233003406042577446860441643627730142058132783586416354572132136590453914654404208073884697402414835416535746171177984502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2233003406042577446860441643627730142058132783586416354572132136590453914654404208073884697402414835416535746171177984502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4626854180606897134459809048170536560580762681426536594673322813590052715227592073454736290747380903619401 : Int) * 2233003406042577446860441643627730142058132783586416354572132136590453914654404208073884697402414835416535746171177984502601 = (4626854180606897134459809048170536560580762681426536594673322813590052715227592073454736290747380903619401 : Int) * 2233003406042577446860441643627730142058132783586416354572132136590453914654404208073884697402414835416535746171177984502601 := rfl
  have hBridge19 : (q11EdgeS004G022082P00LogP4 * (q11EdgeS004G022082P00LogY ^ 2)) = q11EdgeS004G022082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P00LogY ^ 2) 4 q11EdgeS004G022082P00LogP4 q11EdgeS004G022082P00LogP5 q11EdgeS004G022082P00LogP4_exact hBridge19
theorem q11EdgeS004G022082P00LogP6_exact : (q11EdgeS004G022082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G022082P00LogP6 := by
  have hBridge1 : q11EdgeS004G022082P00LogP6 = N3.frac (6285545507649363455155398142042549032666240342806358818677281373303572378799974600196793787356555619115166325966734711972898481) (10439201069437405089124671259160347856450421077014097758886864656319943628955654111755405999525602991360882934311126402792843744122694060255171782321) := rfl
  have hBridge2 : q11EdgeS004G022082P00LogP5 = N3.frac (4626854180606897134459809048170536560580762681426536594673322813590052715227592073454736290747380903619401) (2233003406042577446860441643627730142058132783586416354572132136590453914654404208073884697402414835416535746171177984502601) := rfl
  have hBridge3 : q11EdgeS004G022082P00LogY = N3.frac (-36857729741) (2162165525811) := rfl
  have hInt4 : (2162165525811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2162165525811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4674959761005558107207721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-36857729741 : Int) * (-36857729741 : Int) * (4674959761005558107207721 : Int) = (1358492241660595927081 : Int) * 2162165525811 * 2162165525811 := rfl
  have hBridge8 : (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogY) = N3.frac (1358492241660595927081) (4674959761005558107207721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P00LogY ^ 2) = (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogY) := pow_two q11EdgeS004G022082P00LogY
  have hBridge10 : (q11EdgeS004G022082P00LogY ^ 2) = N3.frac (1358492241660595927081) (4674959761005558107207721) := hBridge9.trans hBridge8
  have hInt11 : (2233003406042577446860441643627730142058132783586416354572132136590453914654404208073884697402414835416535746171177984502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4674959761005558107207721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10439201069437405089124671259160347856450421077014097758886864656319943628955654111755405999525602991360882934311126402792843744122694060255171782321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4626854180606897134459809048170536560580762681426536594673322813590052715227592073454736290747380903619401 : Int) * (1358492241660595927081 : Int) * (10439201069437405089124671259160347856450421077014097758886864656319943628955654111755405999525602991360882934311126402792843744122694060255171782321 : Int) = (6285545507649363455155398142042549032666240342806358818677281373303572378799974600196793787356555619115166325966734711972898481 : Int) * 2233003406042577446860441643627730142058132783586416354572132136590453914654404208073884697402414835416535746171177984502601 * 4674959761005558107207721 := rfl
  have hBridge15 : (q11EdgeS004G022082P00LogP5 * (q11EdgeS004G022082P00LogY ^ 2)) = N3.frac (6285545507649363455155398142042549032666240342806358818677281373303572378799974600196793787356555619115166325966734711972898481) (10439201069437405089124671259160347856450421077014097758886864656319943628955654111755405999525602991360882934311126402792843744122694060255171782321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10439201069437405089124671259160347856450421077014097758886864656319943628955654111755405999525602991360882934311126402792843744122694060255171782321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10439201069437405089124671259160347856450421077014097758886864656319943628955654111755405999525602991360882934311126402792843744122694060255171782321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6285545507649363455155398142042549032666240342806358818677281373303572378799974600196793787356555619115166325966734711972898481 : Int) * 10439201069437405089124671259160347856450421077014097758886864656319943628955654111755405999525602991360882934311126402792843744122694060255171782321 = (6285545507649363455155398142042549032666240342806358818677281373303572378799974600196793787356555619115166325966734711972898481 : Int) * 10439201069437405089124671259160347856450421077014097758886864656319943628955654111755405999525602991360882934311126402792843744122694060255171782321 := rfl
  have hBridge19 : (q11EdgeS004G022082P00LogP5 * (q11EdgeS004G022082P00LogY ^ 2)) = q11EdgeS004G022082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P00LogY ^ 2) 5 q11EdgeS004G022082P00LogP5 q11EdgeS004G022082P00LogP6 q11EdgeS004G022082P00LogP5_exact hBridge19
def q11EdgeS004G022082P00LogPositive : QI := ⟨((743378553251 : Rat) / 549755813888), ((185844638313 : Rat) / 137438953472)⟩
theorem q11EdgeS004G022082P00LogPositive_exact : logPos q11EdgeS004G022082P00LogArgument q11EdgeS004G022082P00LogK = q11EdgeS004G022082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G022082P00LogArgument q11EdgeS004G022082P00LogK q11EdgeS004G022082P00LogDown q11EdgeS004G022082P00LogUp q11EdgeS004G022082P00LogY q11EdgeS004G022082P00LogH0 q11EdgeS004G022082P00LogP6 q11EdgeS004G022082P00LogPositive
    q11EdgeS004G022082P00LogDown_exact q11EdgeS004G022082P00LogUp_exact q11EdgeS004G022082P00LogY_exact q11EdgeS004G022082P00LogH0_exact q11EdgeS004G022082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P00LogDown = N3.frac (1062653898035) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G022082P00LogUp = N3.frac (265663474509) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G022082P00LogY = N3.frac (-36857729741) (2162165525811) := rfl
  have hBridge7 : q11EdgeS004G022082P00LogH0 = N3.frac (122827085657564854172888894484768910695902877913215020911794290446011015834076838598056594102050206716199605753868976675350836) (122815187332341759577324290399525157813197303097252899501467267512474965305992231444063658357132815947909466039414789147643055) := rfl
  have hBridge8 : q11EdgeS004G022082P00LogP6 = N3.frac (6285545507649363455155398142042549032666240342806358818677281373303572378799974600196793787356555619115166325966734711972898481) (10439201069437405089124671259160347856450421077014097758886864656319943628955654111755405999525602991360882934311126402792843744122694060255171782321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1062653898035 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1062653898034 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G022082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2162165525811 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2162165525810 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-36857729741 : Int) * 1 < (0 : Int) * 2162165525811 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36857729740 rfl
  have hBridge16 : q11EdgeS004G022082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G022082P00LogY) = N3.frac (36857729741) (2162165525811) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-36857729741) (2162165525811))
  have hInt18 : (2162165525811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (122815187332341759577324290399525157813197303097252899501467267512474965305992231444063658357132815947909466039414789147643055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (265546764096009187002458319464151772107894501766358954320234314227115831362804675609335107706306339416374757025335525228143342525417392605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-36857729741 : Int) * (122827085657564854172888894484768910695902877913215020911794290446011015834076838598056594102050206716199605753868976675350836 : Int) * (265546764096009187002458319464151772107894501766358954320234314227115831362804675609335107706306339416374757025335525228143342525417392605 : Int) = (-4527127528041182667284414962139877951268552510109397293188577356645932373121275815274847273236301093158868155486851307424313809646413476 : Int) * 2162165525811 * 122815187332341759577324290399525157813197303097252899501467267512474965305992231444063658357132815947909466039414789147643055 := rfl
  have hBridge22 : (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogH0) = N3.frac (-4527127528041182667284414962139877951268552510109397293188577356645932373121275815274847273236301093158868155486851307424313809646413476) (265546764096009187002458319464151772107894501766358954320234314227115831362804675609335107706306339416374757025335525228143342525417392605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (265546764096009187002458319464151772107894501766358954320234314227115831362804675609335107706306339416374757025335525228143342525417392605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (265546764096009187002458319464151772107894501766358954320234314227115831362804675609335107706306339416374757025335525228143342525417392605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4527127528041182667284414962139877951268552510109397293188577356645932373121275815274847273236301093158868155486851307424313809646413476 : Int) * (265546764096009187002458319464151772107894501766358954320234314227115831362804675609335107706306339416374757025335525228143342525417392605 : Int) = (-9054255056082365334568829924279755902537105020218794586377154713291864746242551630549694546472602186317736310973702614848627619292826952 : Int) * 1 * 265546764096009187002458319464151772107894501766358954320234314227115831362804675609335107706306339416374757025335525228143342525417392605 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogH0)) = N3.frac (-9054255056082365334568829924279755902537105020218794586377154713291864746242551630549694546472602186317736310973702614848627619292826952) (265546764096009187002458319464151772107894501766358954320234314227115831362804675609335107706306339416374757025335525228143342525417392605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2162165525811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10439201069437405089124671259160347856450421077014097758886864656319943628955654111755405999525602991360882934311126402792843744122694060255171782321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22571280669346880496478652150794952973403791436034543606703374417693202720746781357345071569186059408372637940122033191762273972919006743689510013554214998987331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36857729741 : Int) * (6285545507649363455155398142042549032666240342806358818677281373303572378799974600196793787356555619115166325966734711972898481 : Int) * (22571280669346880496478652150794952973403791436034543606703374417693202720746781357345071569186059408372637940122033191762273972919006743689510013554214998987331 : Int) = (231670937595696886420799637876657801968753267209707966835079259953836403087641941711717950829095749813981733996745818570140569129127423421 : Int) * 2162165525811 * 10439201069437405089124671259160347856450421077014097758886864656319943628955654111755405999525602991360882934311126402792843744122694060255171782321 := rfl
  have hBridge32 : ((-q11EdgeS004G022082P00LogY) * q11EdgeS004G022082P00LogP6) = N3.frac (231670937595696886420799637876657801968753267209707966835079259953836403087641941711717950829095749813981733996745818570140569129127423421) (22571280669346880496478652150794952973403791436034543606703374417693202720746781357345071569186059408372637940122033191762273972919006743689510013554214998987331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2162165525811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2162165525811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4674959761005558107207721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-36857729741 : Int) * (-36857729741 : Int) * (4674959761005558107207721 : Int) = (1358492241660595927081 : Int) * 2162165525811 * 2162165525811 := rfl
  have hBridge37 : (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogY) = N3.frac (1358492241660595927081) (4674959761005558107207721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G022082P00LogY ^ 2) = (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogY) := pow_two q11EdgeS004G022082P00LogY
  have hBridge39 : (q11EdgeS004G022082P00LogY ^ 2) = N3.frac (1358492241660595927081) (4674959761005558107207721) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4674959761005558107207721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4674959761005558107207721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4674959761005558107207721 - (1358492241660595927081 : Int) * 1) * (4674959761005558107207721 : Int) = (4673601268763897511280640 : Int) * 1 * 4674959761005558107207721 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G022082P00LogY ^ 2)) = N3.frac (4673601268763897511280640) (4674959761005558107207721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (22571280669346880496478652150794952973403791436034543606703374417693202720746781357345071569186059408372637940122033191762273972919006743689510013554214998987331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4674959761005558107207721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (22564721701731925860652853596818623309603292208715687915063043468044721017370806003555586338252743287228646921948867262916212697923556665716268567880044422103040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4673601268763897511280640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (231670937595696886420799637876657801968753267209707966835079259953836403087641941711717950829095749813981733996745818570140569129127423421 : Int) * 4674959761005558107207721 * (22564721701731925860652853596818623309603292208715687915063043468044721017370806003555586338252743287228646921948867262916212697923556665716268567880044422103040 : Int) = (231670937595696886420799637876657801968753267209707966835079259953836403087641941711717950829095749813981733996745818570140569129127423421 : Int) * 22571280669346880496478652150794952973403791436034543606703374417693202720746781357345071569186059408372637940122033191762273972919006743689510013554214998987331 * (4673601268763897511280640 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G022082P00LogY) * q11EdgeS004G022082P00LogP6) / ((1 : Rat) - (q11EdgeS004G022082P00LogY ^ 2))) = N3.frac (231670937595696886420799637876657801968753267209707966835079259953836403087641941711717950829095749813981733996745818570140569129127423421) (22564721701731925860652853596818623309603292208715687915063043468044721017370806003555586338252743287228646921948867262916212697923556665716268567880044422103040) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (22564721701731925860652853596818623309603292208715687915063043468044721017370806003555586338252743287228646921948867262916212697923556665716268567880044422103040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (11282360850865962930326426798409311654801646104357843957531521734022360508685403001777793169126371643614323460974433631458106348961778332858134283940022211051520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (231670937595696886420799637876657801968753267209707966835079259953836403087641941711717950829095749813981733996745818570140569129127423421 : Int) * (11282360850865962930326426798409311654801646104357843957531521734022360508685403001777793169126371643614323460974433631458106348961778332858134283940022211051520 : Int) = (231670937595696886420799637876657801968753267209707966835079259953836403087641941711717950829095749813981733996745818570140569129127423421 : Int) * 1 * 22564721701731925860652853596818623309603292208715687915063043468044721017370806003555586338252743287228646921948867262916212697923556665716268567880044422103040 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G022082P00LogY) * q11EdgeS004G022082P00LogP6) / ((1 : Rat) - (q11EdgeS004G022082P00LogY ^ 2)))) = N3.frac (231670937595696886420799637876657801968753267209707966835079259953836403087641941711717950829095749813981733996745818570140569129127423421) (11282360850865962930326426798409311654801646104357843957531521734022360508685403001777793169126371643614323460974433631458106348961778332858134283940022211051520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G022082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G022082P00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G022082P00LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G022082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((265663474509 : Int) * 1099511627776 - (1062653898035 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G022082P00LogUp - q11EdgeS004G022082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1062653898035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1062653898035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1062653898035 : Int) = (1 : Int) * 1099511627776 * (1062653898035 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G022082P00LogUp - q11EdgeS004G022082P00LogDown) / q11EdgeS004G022082P00LogDown) = N3.frac (1) (1062653898035) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (265546764096009187002458319464151772107894501766358954320234314227115831362804675609335107706306339416374757025335525228143342525417392605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (11282360850865962930326426798409311654801646104357843957531521734022360508685403001777793169126371643614323460974433631458106348961778332858134283940022211051520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (124105969359525592233590694782502428202818107147936283532846739074245965595539433019555724860390088079757558070718769946039169838579561661439477123340244321566720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9054255056082365334568829924279755902537105020218794586377154713291864746242551630549694546472602186317736310973702614848627619292826952 : Int) * 11282360850865962930326426798409311654801646104357843957531521734022360508685403001777793169126371643614323460974433631458106348961778332858134283940022211051520 - (231670937595696886420799637876657801968753267209707966835079259953836403087641941711717950829095749813981733996745818570140569129127423421 : Int) * 265546764096009187002458319464151772107894501766358954320234314227115831362804675609335107706306339416374757025335525228143342525417392605) * (124105969359525592233590694782502428202818107147936283532846739074245965595539433019555724860390088079757558070718769946039169838579561661439477123340244321566720 : Int) = (-4231597791781847664394708199953450427516720683129568018111912366649408891394200504962900268899809203428059456579088748856634259257513752818925554246905944438559 : Int) * 265546764096009187002458319464151772107894501766358954320234314227115831362804675609335107706306339416374757025335525228143342525417392605 * 11282360850865962930326426798409311654801646104357843957531521734022360508685403001777793169126371643614323460974433631458106348961778332858134283940022211051520 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082P00LogY) * q11EdgeS004G022082P00LogP6) / ((1 : Rat) - (q11EdgeS004G022082P00LogY ^ 2))))) = N3.frac (-4231597791781847664394708199953450427516720683129568018111912366649408891394200504962900268899809203428059456579088748856634259257513752818925554246905944438559) (124105969359525592233590694782502428202818107147936283532846739074245965595539433019555724860390088079757558070718769946039169838579561661439477123340244321566720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G022082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (124105969359525592233590694782502428202818107147936283532846739074245965595539433019555724860390088079757558070718769946039169838579561661439477123340244321566720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (11835667549088057731017178991556399174005327906411770203861879260468098220399802495914051519431122596717601592132451052287976249559360662597606384595894272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4231597791781847664394708199953450427516720683129568018111912366649408891394200504962900268899809203428059456579088748856634259257513752818925554246905944438559 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 124105969359525592233590694782502428202818107147936283532846739074245965595539433019555724860390088079757558070718769946039169838579561661439477123340244321566720) * (11835667549088057731017178991556399174005327906411770203861879260468098220399802495914051519431122596717601592132451052287976249559360662597606384595894272000000000000000000000 : Int) = (16004162570252075572178309692826015466517984077176266857097366343304749761008491452251577358731318591985012765742328799245920718869832009071096826530706057592993131457835059473 : Int) * 124105969359525592233590694782502428202818107147936283532846739074245965595539433019555724860390088079757558070718769946039169838579561661439477123340244321566720 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082P00LogY) * q11EdgeS004G022082P00LogP6) / ((1 : Rat) - (q11EdgeS004G022082P00LogY ^ 2))))) + ((q11EdgeS004G022082P00LogK : Rat) * L2.lo)) = N3.frac (16004162570252075572178309692826015466517984077176266857097366343304749761008491452251577358731318591985012765742328799245920718869832009071096826530706057592993131457835059473) (11835667549088057731017178991556399174005327906411770203861879260468098220399802495914051519431122596717601592132451052287976249559360662597606384595894272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (265546764096009187002458319464151772107894501766358954320234314227115831362804675609335107706306339416374757025335525228143342525417392605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (11282360850865962930326426798409311654801646104357843957531521734022360508685403001777793169126371643614323460974433631458106348961778332858134283940022211051520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (41368656453175197411196898260834142734272702382645427844282246358081988531846477673185241620130029359919186023572923315346389946193187220479825707780081440522240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9054255056082365334568829924279755902537105020218794586377154713291864746242551630549694546472602186317736310973702614848627619292826952 : Int) * 11282360850865962930326426798409311654801646104357843957531521734022360508685403001777793169126371643614323460974433631458106348961778332858134283940022211051520 + (231670937595696886420799637876657801968753267209707966835079259953836403087641941711717950829095749813981733996745818570140569129127423421 : Int) * 265546764096009187002458319464151772107894501766358954320234314227115831362804675609335107706306339416374757025335525228143342525417392605) * (41368656453175197411196898260834142734272702382645427844282246358081988531846477673185241620130029359919186023572923315346389946193187220479825707780081440522240 : Int) = (-1410532597260615888129870479775448365338487697032093848822866598256931772041276253747971956010627026903467220553616214120242220369861781603460820575355047041099 : Int) * 265546764096009187002458319464151772107894501766358954320234314227115831362804675609335107706306339416374757025335525228143342525417392605 * 11282360850865962930326426798409311654801646104357843957531521734022360508685403001777793169126371643614323460974433631458106348961778332858134283940022211051520 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082P00LogY) * q11EdgeS004G022082P00LogP6) / ((1 : Rat) - (q11EdgeS004G022082P00LogY ^ 2))))) = N3.frac (-1410532597260615888129870479775448365338487697032093848822866598256931772041276253747971956010627026903467220553616214120242220369861781603460820575355047041099) (41368656453175197411196898260834142734272702382645427844282246358081988531846477673185241620130029359919186023572923315346389946193187220479825707780081440522240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (41368656453175197411196898260834142734272702382645427844282246358081988531846477673185241620130029359919186023572923315346389946193187220479825707780081440522240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1062653898035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (8273731290635039482239379652166828546854540476529085568856449271616397706369295534637048324026005871983837204714584663069277989238637444095965141556016288104448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1410532597260615888129870479775448365338487697032093848822866598256931772041276253747971956010627026903467220553616214120242220369861781603460820575355047041099 : Int) * 1062653898035 + (1 : Int) * 41368656453175197411196898260834142734272702382645427844282246358081988531846477673185241620130029359919186023572923315346389946193187220479825707780081440522240) * (8273731290635039482239379652166828546854540476529085568856449271616397706369295534637048324026005871983837204714584663069277989238637444095965141556016288104448 : Int) = (-282106519444337264163524695039182384295760927698966341008914390555350246183999592000276607700793040342420773044264411919361426606874868312522052115152470341647 : Int) * 41368656453175197411196898260834142734272702382645427844282246358081988531846477673185241620130029359919186023572923315346389946193187220479825707780081440522240 * 1062653898035 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082P00LogY) * q11EdgeS004G022082P00LogP6) / ((1 : Rat) - (q11EdgeS004G022082P00LogY ^ 2))))) + ((q11EdgeS004G022082P00LogUp - q11EdgeS004G022082P00LogDown) / q11EdgeS004G022082P00LogDown)) = N3.frac (-282106519444337264163524695039182384295760927698966341008914390555350246183999592000276607700793040342420773044264411919361426606874868312522052115152470341647) (8273731290635039482239379652166828546854540476529085568856449271616397706369295534637048324026005871983837204714584663069277989238637444095965141556016288104448) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G022082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (8273731290635039482239379652166828546854540476529085568856449271616397706369295534637048324026005871983837204714584663069277989238637444095965141556016288104448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3945222516362685910339059663852133058001775968803923401287293086822699406799934165304683839810374198905867197377483684095992083186453554199202128198631424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-282106519444337264163524695039182384295760927698966341008914390555350246183999592000276607700793040342420773044264411919361426606874868312522052115152470341647 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 8273731290635039482239379652166828546854540476529085568856449271616397706369295534637048324026005871983837204714584663069277989238637444095965141556016288104448) * (3945222516362685910339059663852133058001775968803923401287293086822699406799934165304683839810374198905867197377483684095992083186453554199202128198631424000000000000000000000 : Int) = (5334720856754404470250272190021899089360017931439141900344248225866516132980737668147682917584403473645007666560687522131812846291617010608053759637177606045501601294262855589 : Int) * 8273731290635039482239379652166828546854540476529085568856449271616397706369295534637048324026005871983837204714584663069277989238637444095965141556016288104448 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082P00LogY) * q11EdgeS004G022082P00LogP6) / ((1 : Rat) - (q11EdgeS004G022082P00LogY ^ 2))))) + ((q11EdgeS004G022082P00LogUp - q11EdgeS004G022082P00LogDown) / q11EdgeS004G022082P00LogDown)) + ((q11EdgeS004G022082P00LogK : Rat) * L2.hi)) = N3.frac (5334720856754404470250272190021899089360017931439141900344248225866516132980737668147682917584403473645007666560687522131812846291617010608053759637177606045501601294262855589) (3945222516362685910339059663852133058001775968803923401287293086822699406799934165304683839810374198905867197377483684095992083186453554199202128198631424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (11835667549088057731017178991556399174005327906411770203861879260468098220399802495914051519431122596717601592132451052287976249559360662597606384595894272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1486757106502 : Int) * 11835667549088057731017178991556399174005327906411770203861879260468098220399802495914051519431122596717601592132451052287976249559360662597606384595894272000000000000000000000 ≤ (16004162570252075572178309692826015466517984077176266857097366343304749761008491452251577358731318591985012765742328799245920718869832009071096826530706057592993131457835059473 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7812806038107413738356489665076567405649460072658571295968944718447583585861087249086330322803787125416412607069135292240160140771305939571367842819725917191778150079998722048 rfl
  have hInt115 : (16004162570252075572178309692826015466517984077176266857097366343304749761008491452251577358731318591985012765742328799245920718869832009071096826530706057592993131457835059473 : Int) * 1099511627776 < ((1486757106502 : Int)+1) * 11835667549088057731017178991556399174005327906411770203861879260468098220399802495914051519431122596717601592132451052287976249559360662597606384595894272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4022861510980643992660689326479831768355867833753198907892934542020514634538715246827721196627335471301188985063315760047816108788054723026238541776168354808221849920001277951 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082P00LogY) * q11EdgeS004G022082P00LogP6) / ((1 : Rat) - (q11EdgeS004G022082P00LogY ^ 2))))) + ((q11EdgeS004G022082P00LogK : Rat) * L2.lo))) = N3.frac (1486757106502) 1099511627776 := root129_rdn_cert (1486757106502 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3945222516362685910339059663852133058001775968803923401287293086822699406799934165304683839810374198905867197377483684095992083186453554199202128198631424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1486757106504 : Int)-1) * 3945222516362685910339059663852133058001775968803923401287293086822699406799934165304683839810374198905867197377483684095992083186453554199202128198631424000000000000000000000 < (5334720856754404470250272190021899089360017931439141900344248225866516132980737668147682917584403473645007666560687522131812846291617010608053759637177606045501601294262855589 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2741107169260904267365484669771887475038527276204326395661533634211110139013112406240813010397392593211348939191859362396542029426207402152877198693773689469500718675409240063 rfl
  have hInt119 : (5334720856754404470250272190021899089360017931439141900344248225866516132980737668147682917584403473645007666560687522131812846291617010608053759637177606045501601294262855589 : Int) * 1099511627776 ≤ (1486757106504 : Int) * 3945222516362685910339059663852133058001775968803923401287293086822699406799934165304683839810374198905867197377483684095992083186453554199202128198631424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1204115347101781642973574994080245582963248692599597005625759452611589267786821759063870829412981605694518258185624321699450053760246152046324929504857734530499281324590759936 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082P00LogY) * q11EdgeS004G022082P00LogP6) / ((1 : Rat) - (q11EdgeS004G022082P00LogY ^ 2))))) + ((q11EdgeS004G022082P00LogUp - q11EdgeS004G022082P00LogDown) / q11EdgeS004G022082P00LogDown)) + ((q11EdgeS004G022082P00LogK : Rat) * L2.hi))) = N3.frac (1486757106504) 1099511627776 := root129_rup_cert (1486757106504 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G022082P00LogPositive.lo = N3.frac (743378553251) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G022082P00LogPositive.hi = N3.frac (185844638313) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1486757106502 : Int) * 549755813888 = (743378553251 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082P00LogY) * q11EdgeS004G022082P00LogP6) / ((1 : Rat) - (q11EdgeS004G022082P00LogY ^ 2))))) + ((q11EdgeS004G022082P00LogK : Rat) * L2.lo))) = q11EdgeS004G022082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1486757106504 : Int) * 137438953472 = (185844638313 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G022082P00LogY * q11EdgeS004G022082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082P00LogY) * q11EdgeS004G022082P00LogP6) / ((1 : Rat) - (q11EdgeS004G022082P00LogY ^ 2))))) + ((q11EdgeS004G022082P00LogUp - q11EdgeS004G022082P00LogDown) / q11EdgeS004G022082P00LogDown)) + ((q11EdgeS004G022082P00LogK : Rat) * L2.hi))) = q11EdgeS004G022082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G022082P00LogValue : QI := ⟨((743378553251 : Rat) / 549755813888), ((185844638313 : Rat) / 137438953472)⟩
theorem q11EdgeS004G022082P00LogValue_exact : logI q11EdgeS004G022082P00LogArgument = q11EdgeS004G022082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G022082P00LogArgument q11EdgeS004G022082P00LogK q11EdgeS004G022082P00LogPositive q11EdgeS004G022082P00LogValue q11EdgeS004G022082P00LogK_exact q11EdgeS004G022082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P00LogArgument = N3.frac (130675401735686271797881186634518886731271361) (33801956577382884354898591649445684025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (33801956577382884354898591649445684025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33801956577382884354898591649445684024999999 rfl
  have hInt7 : (0 : Int) * 33801956577382884354898591649445684025000000 < (130675401735686271797881186634518886731271361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130675401735686271797881186634518886731271360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G022082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G022082P00LogPositive.lo = N3.frac (743378553251) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G022082P00LogPositive.hi = N3.frac (185844638313) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G022082P00LogValue.lo = N3.frac (743378553251) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G022082P00LogValue.hi = N3.frac (185844638313) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (743378553251 : Int) * 549755813888 = (743378553251 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G022082P00LogPositive.lo = q11EdgeS004G022082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (185844638313 : Int) * 137438953472 = (185844638313 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G022082P00LogPositive.hi = q11EdgeS004G022082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G022082P00AtanMagnitude : Rat := ((3485419735688038693173 : Rat) / 1539915045650000000000)
def q11EdgeS004G022082P00AtanReduced : Rat := ((1539915045650000000000 : Rat) / 3485419735688038693173)
def q11EdgeS004G022082P00AtanRatio : Rat := ((-405589644388038693173 : Rat) / 8510754517026077386346)
def q11EdgeS004G022082P00AtanDown : Rat := ((-13099617937 : Rat) / 274877906944)
def q11EdgeS004G022082P00AtanUp : Rat := ((-52398471747 : Rat) / 1099511627776)
def q11EdgeS004G022082P00AtanIndex : Nat := 2
theorem q11EdgeS004G022082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G022082P00AtanArgument = q11EdgeS004G022082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G022082P00AtanArgument = N3.frac (3485419735688038693173) (1539915045650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1539915045650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1539915045649999999999 rfl
  have hInt5 : (0 : Int) * 1539915045650000000000 ≤ (3485419735688038693173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3485419735688038693173 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G022082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G022082P00AtanMagnitude = N3.frac (3485419735688038693173) (1539915045650000000000) := rfl
  have hInt8 : (1539915045650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1539915045650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3485419735688038693173 : Int) * 1539915045650000000000 = (3485419735688038693173 : Int) * 1539915045650000000000 := rfl
  have hBridge11 : q11EdgeS004G022082P00AtanArgument = q11EdgeS004G022082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G022082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G022082P00AtanMagnitude = q11EdgeS004G022082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G022082P00AtanMagnitude = N3.frac (3485419735688038693173) (1539915045650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1539915045650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1539915045649999999999 rfl
  have hInt5 : (1 : Int) * 1539915045650000000000 < (3485419735688038693173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1945504690038038693172 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G022082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1539915045650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3485419735688038693173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3485419735688038693173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1539915045650000000000 * (3485419735688038693173 : Int) = (1539915045650000000000 : Int) * 1 * (3485419735688038693173 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G022082P00AtanMagnitude) = N3.frac (1539915045650000000000) (3485419735688038693173) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G022082P00AtanReduced = N3.frac (1539915045650000000000) (3485419735688038693173) := rfl
  have hInt14 : (3485419735688038693173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3485419735688038693173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1539915045650000000000 : Int) * 3485419735688038693173 = (1539915045650000000000 : Int) * 3485419735688038693173 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G022082P00AtanMagnitude) = q11EdgeS004G022082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G022082P00AtanIndex_exact : atIdx q11EdgeS004G022082P00AtanReduced = q11EdgeS004G022082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G022082P00AtanReduced = N3.frac (1539915045650000000000) (3485419735688038693173) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3485419735688038693173 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3485419735688038693172 rfl
  have hInt12 : (1 : Int) * 3485419735688038693173 ≤ (1539915045650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8833900629511961306827 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G022082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (3485419735688038693173 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3485419735688038693172 rfl
  have hInt24 : (3 : Int) * 3485419735688038693173 ≤ (1539915045650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1863061158135883920481 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G022082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (3485419735688038693173 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3485419735688038693172 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1539915045650000000000 : Int) * 8 < (5 : Int) * 3485419735688038693173 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5107778313240193465864 rfl
  have hBridge37 : q11EdgeS004G022082P00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G022082P00AtanIndex]
theorem q11EdgeS004G022082P00AtanRatio_exact : (q11EdgeS004G022082P00AtanReduced - (q11EdgeS004G022082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G022082P00AtanReduced * ((q11EdgeS004G022082P00AtanIndex : Rat) / 4)) = q11EdgeS004G022082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G022082P00AtanReduced = N3.frac (1539915045650000000000) (3485419735688038693173) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G022082P00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G022082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G022082P00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G022082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3485419735688038693173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6970839471376077386346 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1539915045650000000000 : Int) * 2 - (1 : Int) * 3485419735688038693173) * (6970839471376077386346 : Int) = (-405589644388038693173 : Int) * 3485419735688038693173 * 2 := rfl
  have hBridge16 : (q11EdgeS004G022082P00AtanReduced - ((q11EdgeS004G022082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-405589644388038693173) (6970839471376077386346) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3485419735688038693173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3485419735688038693173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1539915045650000000000 : Int) * (1 : Int) * (3485419735688038693173 : Int) = (769957522825000000000 : Int) * 3485419735688038693173 * 2 := rfl
  have hBridge22 : (q11EdgeS004G022082P00AtanReduced * ((q11EdgeS004G022082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (769957522825000000000) (3485419735688038693173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3485419735688038693173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3485419735688038693173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3485419735688038693173 + (769957522825000000000 : Int) * 1) * (3485419735688038693173 : Int) = (4255377258513038693173 : Int) * 1 * 3485419735688038693173 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G022082P00AtanReduced * ((q11EdgeS004G022082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (4255377258513038693173) (3485419735688038693173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6970839471376077386346 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3485419735688038693173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8510754517026077386346 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4255377258513038693173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-405589644388038693173 : Int) * 3485419735688038693173 * (8510754517026077386346 : Int) = (-405589644388038693173 : Int) * 6970839471376077386346 * (4255377258513038693173 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G022082P00AtanReduced - ((q11EdgeS004G022082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G022082P00AtanReduced * ((q11EdgeS004G022082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-405589644388038693173) (8510754517026077386346) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G022082P00AtanRatio = N3.frac (-405589644388038693173) (8510754517026077386346) := rfl
  have hInt35 : (8510754517026077386346 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8510754517026077386346 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-405589644388038693173 : Int) * 8510754517026077386346 = (-405589644388038693173 : Int) * 8510754517026077386346 := rfl
  have hBridge38 : ((q11EdgeS004G022082P00AtanReduced - ((q11EdgeS004G022082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G022082P00AtanReduced * ((q11EdgeS004G022082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G022082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G022082P00AtanDown_exact : rdn q11EdgeS004G022082P00AtanRatio = q11EdgeS004G022082P00AtanDown := by
  have hBridge1 : q11EdgeS004G022082P00AtanRatio = N3.frac (-405589644388038693173) (8510754517026077386346) := rfl
  have hInt2 : 0 < (8510754517026077386346 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-52398471748 : Int) * 8510754517026077386346 ≤ (-405589644388038693173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4372893992995513579560 rfl
  have hInt4 : (-405589644388038693173 : Int) * 1099511627776 < ((-52398471748 : Int)+1) * 8510754517026077386346 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4137860524030563806785 rfl
  have hBridge5 : (rdn q11EdgeS004G022082P00AtanRatio) = N3.frac (-52398471748) 1099511627776 := root129_rdn_cert (-52398471748 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G022082P00AtanDown = N3.frac (-13099617937) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-52398471748 : Int) * 274877906944 = (-13099617937 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G022082P00AtanRatio) = q11EdgeS004G022082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G022082P00AtanUp_exact : rup q11EdgeS004G022082P00AtanRatio = q11EdgeS004G022082P00AtanUp := by
  have hBridge1 : q11EdgeS004G022082P00AtanRatio = N3.frac (-405589644388038693173) (8510754517026077386346) := rfl
  have hInt2 : 0 < (8510754517026077386346 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-52398471747 : Int)-1) * 8510754517026077386346 < (-405589644388038693173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4372893992995513579559 rfl
  have hInt4 : (-405589644388038693173 : Int) * 1099511627776 ≤ (-52398471747 : Int) * 8510754517026077386346 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4137860524030563806786 rfl
  have hBridge5 : (rup q11EdgeS004G022082P00AtanRatio) = N3.frac (-52398471747) 1099511627776 := root129_rup_cert (-52398471747 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G022082P00AtanUp = N3.frac (-52398471747) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-52398471747 : Int) * 1099511627776 = (-52398471747 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G022082P00AtanRatio) = q11EdgeS004G022082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G022082P00AtanH0 : Rat := ((1218077996033839913297106258251749066256327110602887678090683341011369091605609020131388302048156529664331174466284979 : Rat) / (495 * 2 ^ 380))
def q11EdgeS004G022082P00AtanH1 : Rat := ((5370458743045936140898743593174450199547341420993264455968504973427577881435456199956427286189 : Rat) / (495 * 2 ^ 304))
def q11EdgeS004G022082P00AtanH2 : Rat := ((42635401511625365129061964217072371296748324160045182354271093018792179 : Rat) / (495 * 2 ^ 228))
def q11EdgeS004G022082P00AtanH3 : Rat := ((564193580337267392090523795934053934314477793279 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G022082P00AtanH4 : Rat := ((829592101074199208386775 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G022082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G022082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G022082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G022082P00AtanP1 : Rat := ((171599990095372135969 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G022082P00AtanP2 : Rat := ((29446556600731815166213924939289423568961 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G022082P00AtanP3 : Rat := ((5053028821028394475148006978379146475790542885252581740058209 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G022082P00AtanP4 : Rat := ((867099695640102433425849050303375864395529202127176996884806054439028122722619521 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G022082P00AtanP5 : Rat := ((148794299183541771246117728543346641401317250768574868454645958670703493923073688717921277428665650849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G022082P00AtanP6 : Rat := ((25533100266143606243560901251136832801017114412740853277074354068045916130263193872573153094358220756996762661010708287681 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G022082P00AtanH6_exact : hsum (-q11EdgeS004G022082P00AtanDown ^ 2) 6 0 = q11EdgeS004G022082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G022082P00AtanDown = N3.frac (-13099617937) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13099617937 : Int) * (-13099617937 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (171599990095372135969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G022082P00AtanDown * q11EdgeS004G022082P00AtanDown) = N3.frac (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P00AtanDown ^ 2) = (q11EdgeS004G022082P00AtanDown * q11EdgeS004G022082P00AtanDown) := pow_two q11EdgeS004G022082P00AtanDown
  have hBridge8 : (q11EdgeS004G022082P00AtanDown ^ 2) = N3.frac (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P00AtanDown ^ 2)) = N3.frac (-171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G022082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G022082P00AtanH5_exact : hsum (-q11EdgeS004G022082P00AtanDown ^ 2) 5 1 = q11EdgeS004G022082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G022082P00AtanDown = N3.frac (-13099617937) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13099617937 : Int) * (-13099617937 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (171599990095372135969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G022082P00AtanDown * q11EdgeS004G022082P00AtanDown) = N3.frac (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P00AtanDown ^ 2) = (q11EdgeS004G022082P00AtanDown * q11EdgeS004G022082P00AtanDown) := pow_two q11EdgeS004G022082P00AtanDown
  have hBridge8 : (q11EdgeS004G022082P00AtanDown ^ 2) = N3.frac (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P00AtanDown ^ 2)) = N3.frac (-171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-171599990095372135969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P00AtanDown ^ 2)) * q11EdgeS004G022082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G022082P00AtanDown ^ 2)) * q11EdgeS004G022082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G022082P00AtanDown ^ 2)) * q11EdgeS004G022082P00AtanH6)) = q11EdgeS004G022082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P00AtanDown ^ 2) 5 0 q11EdgeS004G022082P00AtanH6 q11EdgeS004G022082P00AtanH5 q11EdgeS004G022082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b40ac6ae45c95d26 : q11EdgeS004G022082P00AtanH4 = N3.frac (829592101074199208386775) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G022082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P00AtanH4_exact : hsum (-q11EdgeS004G022082P00AtanDown ^ 2) 4 2 = q11EdgeS004G022082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G022082P00AtanDown = N3.frac (-13099617937) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13099617937 : Int) * (-13099617937 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (171599990095372135969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G022082P00AtanDown * q11EdgeS004G022082P00AtanDown) = N3.frac (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P00AtanDown ^ 2) = (q11EdgeS004G022082P00AtanDown * q11EdgeS004G022082P00AtanDown) := pow_two q11EdgeS004G022082P00AtanDown
  have hBridge8 : (q11EdgeS004G022082P00AtanDown ^ 2) = N3.frac (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P00AtanDown ^ 2)) = N3.frac (-171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P00AtanH4 = N3.frac (829592101074199208386775) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b40ac6ae45c95d26
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-171599990095372135969 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-171599990095372135969 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P00AtanDown ^ 2)) * q11EdgeS004G022082P00AtanH5) = N3.frac (-171599990095372135969) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-171599990095372135969 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829592101074199208386775 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G022082P00AtanDown ^ 2)) * q11EdgeS004G022082P00AtanH5)) = N3.frac (829592101074199208386775) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829592101074199208386775 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829592101074199208386775 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G022082P00AtanDown ^ 2)) * q11EdgeS004G022082P00AtanH5)) = q11EdgeS004G022082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P00AtanDown ^ 2) 4 1 q11EdgeS004G022082P00AtanH5 q11EdgeS004G022082P00AtanH4 q11EdgeS004G022082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b1bca59fcac0ef84 : q11EdgeS004G022082P00AtanH3 = N3.frac (564193580337267392090523795934053934314477793279) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G022082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P00AtanH3_exact : hsum (-q11EdgeS004G022082P00AtanDown ^ 2) 3 3 = q11EdgeS004G022082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G022082P00AtanDown = N3.frac (-13099617937) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13099617937 : Int) * (-13099617937 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (171599990095372135969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G022082P00AtanDown * q11EdgeS004G022082P00AtanDown) = N3.frac (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P00AtanDown ^ 2) = (q11EdgeS004G022082P00AtanDown * q11EdgeS004G022082P00AtanDown) := pow_two q11EdgeS004G022082P00AtanDown
  have hBridge8 : (q11EdgeS004G022082P00AtanDown ^ 2) = N3.frac (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P00AtanDown ^ 2)) = N3.frac (-171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P00AtanH3 = N3.frac (564193580337267392090523795934053934314477793279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b1bca59fcac0ef84
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P00AtanH4 = N3.frac (829592101074199208386775) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b40ac6ae45c95d26
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-171599990095372135969 : Int) * (829592101074199208386775 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-142357996327531544079635423992305670441409975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P00AtanDown ^ 2)) * q11EdgeS004G022082P00AtanH4) = N3.frac (-142357996327531544079635423992305670441409975) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-142357996327531544079635423992305670441409975 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564193580337267392090523795934053934314477793279 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G022082P00AtanDown ^ 2)) * q11EdgeS004G022082P00AtanH4)) = N3.frac (564193580337267392090523795934053934314477793279) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564193580337267392090523795934053934314477793279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564193580337267392090523795934053934314477793279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G022082P00AtanDown ^ 2)) * q11EdgeS004G022082P00AtanH4)) = q11EdgeS004G022082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P00AtanDown ^ 2) 3 2 q11EdgeS004G022082P00AtanH4 q11EdgeS004G022082P00AtanH3 q11EdgeS004G022082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_560e855399824266 : q11EdgeS004G022082P00AtanH2 = N3.frac (42635401511625365129061964217072371296748324160045182354271093018792179) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G022082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P00AtanH2_exact : hsum (-q11EdgeS004G022082P00AtanDown ^ 2) 2 4 = q11EdgeS004G022082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G022082P00AtanDown = N3.frac (-13099617937) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13099617937 : Int) * (-13099617937 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (171599990095372135969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G022082P00AtanDown * q11EdgeS004G022082P00AtanDown) = N3.frac (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P00AtanDown ^ 2) = (q11EdgeS004G022082P00AtanDown * q11EdgeS004G022082P00AtanDown) := pow_two q11EdgeS004G022082P00AtanDown
  have hBridge8 : (q11EdgeS004G022082P00AtanDown ^ 2) = N3.frac (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P00AtanDown ^ 2)) = N3.frac (-171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P00AtanH2 = N3.frac (42635401511625365129061964217072371296748324160045182354271093018792179) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_560e855399824266
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P00AtanH3 = N3.frac (564193580337267392090523795934053934314477793279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b1bca59fcac0ef84
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-171599990095372135969 : Int) * (564193580337267392090523795934053934314477793279 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-13830801828249661138117536153344738058582521051816891159405123193193 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P00AtanDown ^ 2)) * q11EdgeS004G022082P00AtanH3) = N3.frac (-13830801828249661138117536153344738058582521051816891159405123193193) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-13830801828249661138117536153344738058582521051816891159405123193193 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42635401511625365129061964217072371296748324160045182354271093018792179 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G022082P00AtanDown ^ 2)) * q11EdgeS004G022082P00AtanH3)) = N3.frac (42635401511625365129061964217072371296748324160045182354271093018792179) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42635401511625365129061964217072371296748324160045182354271093018792179 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42635401511625365129061964217072371296748324160045182354271093018792179 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G022082P00AtanDown ^ 2)) * q11EdgeS004G022082P00AtanH3)) = q11EdgeS004G022082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P00AtanDown ^ 2) 2 3 q11EdgeS004G022082P00AtanH3 q11EdgeS004G022082P00AtanH2 q11EdgeS004G022082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fa4caec705b21c2f : q11EdgeS004G022082P00AtanH1 = N3.frac (5370458743045936140898743593174450199547341420993264455968504973427577881435456199956427286189) (((495 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G022082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P00AtanH1_exact : hsum (-q11EdgeS004G022082P00AtanDown ^ 2) 1 5 = q11EdgeS004G022082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G022082P00AtanDown = N3.frac (-13099617937) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13099617937 : Int) * (-13099617937 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (171599990095372135969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G022082P00AtanDown * q11EdgeS004G022082P00AtanDown) = N3.frac (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P00AtanDown ^ 2) = (q11EdgeS004G022082P00AtanDown * q11EdgeS004G022082P00AtanDown) := pow_two q11EdgeS004G022082P00AtanDown
  have hBridge8 : (q11EdgeS004G022082P00AtanDown ^ 2) = N3.frac (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P00AtanDown ^ 2)) = N3.frac (-171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P00AtanH1 = N3.frac (5370458743045936140898743593174450199547341420993264455968504973427577881435456199956427286189) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_fa4caec705b21c2f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P00AtanH2 = N3.frac (42635401511625365129061964217072371296748324160045182354271093018792179) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_560e855399824266
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-171599990095372135969 : Int) * (42635401511625365129061964217072371296748324160045182354271093018792179 : Int) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (-7316234477107126849953024226308145628535138284807245710905812867988749939752704367741786451 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P00AtanDown ^ 2)) * q11EdgeS004G022082P00AtanH2) = N3.frac (-7316234477107126849953024226308145628535138284807245710905812867988749939752704367741786451) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 304 : Nat) : Int) + (-7316234477107126849953024226308145628535138284807245710905812867988749939752704367741786451 : Int) * 3) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (5370458743045936140898743593174450199547341420993264455968504973427577881435456199956427286189 : Int) * 3 * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G022082P00AtanDown ^ 2)) * q11EdgeS004G022082P00AtanH2)) = N3.frac (5370458743045936140898743593174450199547341420993264455968504973427577881435456199956427286189) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (5370458743045936140898743593174450199547341420993264455968504973427577881435456199956427286189 : Int) * ((495 * 2 ^ 304 : Nat) : Int) = (5370458743045936140898743593174450199547341420993264455968504973427577881435456199956427286189 : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G022082P00AtanDown ^ 2)) * q11EdgeS004G022082P00AtanH2)) = q11EdgeS004G022082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P00AtanDown ^ 2) 1 4 q11EdgeS004G022082P00AtanH2 q11EdgeS004G022082P00AtanH1 q11EdgeS004G022082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_88d1bdaff0ea886e : q11EdgeS004G022082P00AtanH0 = N3.frac (1218077996033839913297106258251749066256327110602887678090683341011369091605609020131388302048156529664331174466284979) (((495 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G022082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P00AtanH0_exact : hsum (-q11EdgeS004G022082P00AtanDown ^ 2) 0 6 = q11EdgeS004G022082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G022082P00AtanDown = N3.frac (-13099617937) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13099617937 : Int) * (-13099617937 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (171599990095372135969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G022082P00AtanDown * q11EdgeS004G022082P00AtanDown) = N3.frac (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P00AtanDown ^ 2) = (q11EdgeS004G022082P00AtanDown * q11EdgeS004G022082P00AtanDown) := pow_two q11EdgeS004G022082P00AtanDown
  have hBridge8 : (q11EdgeS004G022082P00AtanDown ^ 2) = N3.frac (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P00AtanDown ^ 2)) = N3.frac (-171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P00AtanH0 = N3.frac (1218077996033839913297106258251749066256327110602887678090683341011369091605609020131388302048156529664331174466284979) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_88d1bdaff0ea886e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P00AtanH1 = N3.frac (5370458743045936140898743593174450199547341420993264455968504973427577881435456199956427286189) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_fa4caec705b21c2f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-171599990095372135969 : Int) * (5370458743045936140898743593174450199547341420993264455968504973427577881435456199956427286189 : Int) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (-921570667114287332776544846443985838327323077137078198966986182482925700085933159240560212345547973123878983832141 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P00AtanDown ^ 2)) * q11EdgeS004G022082P00AtanH1) = N3.frac (-921570667114287332776544846443985838327323077137078198966986182482925700085933159240560212345547973123878983832141) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 380 : Nat) : Int) + (-921570667114287332776544846443985838327323077137078198966986182482925700085933159240560212345547973123878983832141 : Int) * 1) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (1218077996033839913297106258251749066256327110602887678090683341011369091605609020131388302048156529664331174466284979 : Int) * 1 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G022082P00AtanDown ^ 2)) * q11EdgeS004G022082P00AtanH1)) = N3.frac (1218077996033839913297106258251749066256327110602887678090683341011369091605609020131388302048156529664331174466284979) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1218077996033839913297106258251749066256327110602887678090683341011369091605609020131388302048156529664331174466284979 : Int) * ((495 * 2 ^ 380 : Nat) : Int) = (1218077996033839913297106258251749066256327110602887678090683341011369091605609020131388302048156529664331174466284979 : Int) * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G022082P00AtanDown ^ 2)) * q11EdgeS004G022082P00AtanH1)) = q11EdgeS004G022082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P00AtanDown ^ 2) 0 5 q11EdgeS004G022082P00AtanH1 q11EdgeS004G022082P00AtanH0 q11EdgeS004G022082P00AtanH1_exact hBridge33
theorem q11EdgeS004G022082P00AtanP0_exact : (q11EdgeS004G022082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G022082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G022082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G022082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e19c47f30854bb0d : q11EdgeS004G022082P00AtanP1 = N3.frac (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G022082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P00AtanP1_exact : (q11EdgeS004G022082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G022082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G022082P00AtanP1 = N3.frac (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e19c47f30854bb0d
  have hBridge2 : q11EdgeS004G022082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G022082P00AtanDown = N3.frac (-13099617937) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13099617937 : Int) * (-13099617937 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (171599990095372135969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G022082P00AtanDown * q11EdgeS004G022082P00AtanDown) = N3.frac (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P00AtanDown ^ 2) = (q11EdgeS004G022082P00AtanDown * q11EdgeS004G022082P00AtanDown) := pow_two q11EdgeS004G022082P00AtanDown
  have hBridge10 : (q11EdgeS004G022082P00AtanDown ^ 2) = N3.frac (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (171599990095372135969 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (171599990095372135969 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P00AtanP0 * (q11EdgeS004G022082P00AtanDown ^ 2)) = N3.frac (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (171599990095372135969 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (171599990095372135969 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P00AtanP0 * (q11EdgeS004G022082P00AtanDown ^ 2)) = q11EdgeS004G022082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P00AtanDown ^ 2) 0 q11EdgeS004G022082P00AtanP0 q11EdgeS004G022082P00AtanP1 q11EdgeS004G022082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_398f93168269bca3 : q11EdgeS004G022082P00AtanP2 = N3.frac (29446556600731815166213924939289423568961) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G022082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P00AtanP2_exact : (q11EdgeS004G022082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G022082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G022082P00AtanP2 = N3.frac (29446556600731815166213924939289423568961) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_398f93168269bca3
  have hBridge2 : q11EdgeS004G022082P00AtanP1 = N3.frac (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e19c47f30854bb0d
  have hBridge3 : q11EdgeS004G022082P00AtanDown = N3.frac (-13099617937) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13099617937 : Int) * (-13099617937 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (171599990095372135969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G022082P00AtanDown * q11EdgeS004G022082P00AtanDown) = N3.frac (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P00AtanDown ^ 2) = (q11EdgeS004G022082P00AtanDown * q11EdgeS004G022082P00AtanDown) := pow_two q11EdgeS004G022082P00AtanDown
  have hBridge10 : (q11EdgeS004G022082P00AtanDown ^ 2) = N3.frac (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (171599990095372135969 : Int) * (171599990095372135969 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (29446556600731815166213924939289423568961 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P00AtanP1 * (q11EdgeS004G022082P00AtanDown ^ 2)) = N3.frac (29446556600731815166213924939289423568961) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29446556600731815166213924939289423568961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (29446556600731815166213924939289423568961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P00AtanP1 * (q11EdgeS004G022082P00AtanDown ^ 2)) = q11EdgeS004G022082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P00AtanDown ^ 2) 1 q11EdgeS004G022082P00AtanP1 q11EdgeS004G022082P00AtanP2 q11EdgeS004G022082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_91ae3636dd147a79 : q11EdgeS004G022082P00AtanP3 = N3.frac (5053028821028394475148006978379146475790542885252581740058209) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G022082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P00AtanP3_exact : (q11EdgeS004G022082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G022082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G022082P00AtanP3 = N3.frac (5053028821028394475148006978379146475790542885252581740058209) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_91ae3636dd147a79
  have hBridge2 : q11EdgeS004G022082P00AtanP2 = N3.frac (29446556600731815166213924939289423568961) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_398f93168269bca3
  have hBridge3 : q11EdgeS004G022082P00AtanDown = N3.frac (-13099617937) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13099617937 : Int) * (-13099617937 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (171599990095372135969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G022082P00AtanDown * q11EdgeS004G022082P00AtanDown) = N3.frac (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P00AtanDown ^ 2) = (q11EdgeS004G022082P00AtanDown * q11EdgeS004G022082P00AtanDown) := pow_two q11EdgeS004G022082P00AtanDown
  have hBridge10 : (q11EdgeS004G022082P00AtanDown ^ 2) = N3.frac (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29446556600731815166213924939289423568961 : Int) * (171599990095372135969 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (5053028821028394475148006978379146475790542885252581740058209 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P00AtanP2 * (q11EdgeS004G022082P00AtanDown ^ 2)) = N3.frac (5053028821028394475148006978379146475790542885252581740058209) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5053028821028394475148006978379146475790542885252581740058209 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (5053028821028394475148006978379146475790542885252581740058209 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P00AtanP2 * (q11EdgeS004G022082P00AtanDown ^ 2)) = q11EdgeS004G022082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P00AtanDown ^ 2) 2 q11EdgeS004G022082P00AtanP2 q11EdgeS004G022082P00AtanP3 q11EdgeS004G022082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_07851d255e3b702c : q11EdgeS004G022082P00AtanP4 = N3.frac (867099695640102433425849050303375864395529202127176996884806054439028122722619521) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G022082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P00AtanP4_exact : (q11EdgeS004G022082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G022082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G022082P00AtanP4 = N3.frac (867099695640102433425849050303375864395529202127176996884806054439028122722619521) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_07851d255e3b702c
  have hBridge2 : q11EdgeS004G022082P00AtanP3 = N3.frac (5053028821028394475148006978379146475790542885252581740058209) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_91ae3636dd147a79
  have hBridge3 : q11EdgeS004G022082P00AtanDown = N3.frac (-13099617937) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13099617937 : Int) * (-13099617937 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (171599990095372135969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G022082P00AtanDown * q11EdgeS004G022082P00AtanDown) = N3.frac (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P00AtanDown ^ 2) = (q11EdgeS004G022082P00AtanDown * q11EdgeS004G022082P00AtanDown) := pow_two q11EdgeS004G022082P00AtanDown
  have hBridge10 : (q11EdgeS004G022082P00AtanDown ^ 2) = N3.frac (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5053028821028394475148006978379146475790542885252581740058209 : Int) * (171599990095372135969 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (867099695640102433425849050303375864395529202127176996884806054439028122722619521 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P00AtanP3 * (q11EdgeS004G022082P00AtanDown ^ 2)) = N3.frac (867099695640102433425849050303375864395529202127176996884806054439028122722619521) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (867099695640102433425849050303375864395529202127176996884806054439028122722619521 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (867099695640102433425849050303375864395529202127176996884806054439028122722619521 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P00AtanP3 * (q11EdgeS004G022082P00AtanDown ^ 2)) = q11EdgeS004G022082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P00AtanDown ^ 2) 3 q11EdgeS004G022082P00AtanP3 q11EdgeS004G022082P00AtanP4 q11EdgeS004G022082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3ca2ae1de7c666ff : q11EdgeS004G022082P00AtanP5 = N3.frac (148794299183541771246117728543346641401317250768574868454645958670703493923073688717921277428665650849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G022082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P00AtanP5_exact : (q11EdgeS004G022082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G022082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G022082P00AtanP5 = N3.frac (148794299183541771246117728543346641401317250768574868454645958670703493923073688717921277428665650849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3ca2ae1de7c666ff
  have hBridge2 : q11EdgeS004G022082P00AtanP4 = N3.frac (867099695640102433425849050303375864395529202127176996884806054439028122722619521) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_07851d255e3b702c
  have hBridge3 : q11EdgeS004G022082P00AtanDown = N3.frac (-13099617937) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13099617937 : Int) * (-13099617937 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (171599990095372135969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G022082P00AtanDown * q11EdgeS004G022082P00AtanDown) = N3.frac (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P00AtanDown ^ 2) = (q11EdgeS004G022082P00AtanDown * q11EdgeS004G022082P00AtanDown) := pow_two q11EdgeS004G022082P00AtanDown
  have hBridge10 : (q11EdgeS004G022082P00AtanDown ^ 2) = N3.frac (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (867099695640102433425849050303375864395529202127176996884806054439028122722619521 : Int) * (171599990095372135969 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (148794299183541771246117728543346641401317250768574868454645958670703493923073688717921277428665650849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P00AtanP4 * (q11EdgeS004G022082P00AtanDown ^ 2)) = N3.frac (148794299183541771246117728543346641401317250768574868454645958670703493923073688717921277428665650849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (148794299183541771246117728543346641401317250768574868454645958670703493923073688717921277428665650849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (148794299183541771246117728543346641401317250768574868454645958670703493923073688717921277428665650849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P00AtanP4 * (q11EdgeS004G022082P00AtanDown ^ 2)) = q11EdgeS004G022082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P00AtanDown ^ 2) 4 q11EdgeS004G022082P00AtanP4 q11EdgeS004G022082P00AtanP5 q11EdgeS004G022082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_522ac5d722819e9b : q11EdgeS004G022082P00AtanP6 = N3.frac (25533100266143606243560901251136832801017114412740853277074354068045916130263193872573153094358220756996762661010708287681) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G022082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P00AtanP6_exact : (q11EdgeS004G022082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G022082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G022082P00AtanP6 = N3.frac (25533100266143606243560901251136832801017114412740853277074354068045916130263193872573153094358220756996762661010708287681) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_522ac5d722819e9b
  have hBridge2 : q11EdgeS004G022082P00AtanP5 = N3.frac (148794299183541771246117728543346641401317250768574868454645958670703493923073688717921277428665650849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3ca2ae1de7c666ff
  have hBridge3 : q11EdgeS004G022082P00AtanDown = N3.frac (-13099617937) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13099617937 : Int) * (-13099617937 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (171599990095372135969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G022082P00AtanDown * q11EdgeS004G022082P00AtanDown) = N3.frac (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P00AtanDown ^ 2) = (q11EdgeS004G022082P00AtanDown * q11EdgeS004G022082P00AtanDown) := pow_two q11EdgeS004G022082P00AtanDown
  have hBridge10 : (q11EdgeS004G022082P00AtanDown ^ 2) = N3.frac (171599990095372135969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (148794299183541771246117728543346641401317250768574868454645958670703493923073688717921277428665650849 : Int) * (171599990095372135969 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (25533100266143606243560901251136832801017114412740853277074354068045916130263193872573153094358220756996762661010708287681 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P00AtanP5 * (q11EdgeS004G022082P00AtanDown ^ 2)) = N3.frac (25533100266143606243560901251136832801017114412740853277074354068045916130263193872573153094358220756996762661010708287681) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25533100266143606243560901251136832801017114412740853277074354068045916130263193872573153094358220756996762661010708287681 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (25533100266143606243560901251136832801017114412740853277074354068045916130263193872573153094358220756996762661010708287681 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P00AtanP5 * (q11EdgeS004G022082P00AtanDown ^ 2)) = q11EdgeS004G022082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P00AtanDown ^ 2) 5 q11EdgeS004G022082P00AtanP5 q11EdgeS004G022082P00AtanP6 q11EdgeS004G022082P00AtanP5_exact hBridge19
def q11EdgeS004G022082P00AtanSeries : QI := ⟨((-15673166597755197878880911547212515441257955137347249616321656270531517792165252591495981374617913735136631456001049534321825751461438316065635917554079 : Rat) / (6435 * 2 ^ 494)), ((-15673166597455856287537889154150366339861942296454027322778184833515098976696743068940790109077825858583584135853522986980595787684643839694129360871009 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS004G022082P00AtanShifted : QI := ⟨((13058357077506927323488607328739506897610507876126058620763784888313186120543693678758881615531528482042560292948350315201417153800272431421216403979551690133911758481 : Rat) / (613689422607421875 * 2 ^ 494)), ((2611671415507094952453919425444489065888802611176662735849601157154436675850407195345200781006361851392768347455939321384786080512574718349182044376706237806667813347 : Rat) / (122737884521484375 * 2 ^ 494))⟩
def q11EdgeS004G022082P00AtanPositive : QI := ⟨((7249224362289112598979851839051274737035282398743903072773483833599272382478928789075833566876882795687226001511924976758868647193198607727216435552696209001246699037 : Rat) / (122737884521484375 * 2 ^ 494)), ((36246121811474110433837190024374338757704765440458950306550798104893242681695007142058706273410516564025178403244202197660711846461143039728996368507274763561488750959 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS004G022082P00AtanValue : QI := ⟨((1269681747093 : Rat) / 1099511627776), ((1269681747095 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8fa8f9ff77dbd463 : q11EdgeS004G022082P00AtanSeries.lo = N3.frac (-15673166597755197878880911547212515441257955137347249616321656270531517792165252591495981374617913735136631456001049534321825751461438316065635917554079) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G022082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dca9259496f41da4 : q11EdgeS004G022082P00AtanSeries.hi = N3.frac (-15673166597455856287537889154150366339861942296454027322778184833515098976696743068940790109077825858583584135853522986980595787684643839694129360871009) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G022082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P00AtanSeries_exact : atser q11EdgeS004G022082P00AtanRatio = q11EdgeS004G022082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G022082P00AtanRatio q11EdgeS004G022082P00AtanDown q11EdgeS004G022082P00AtanUp q11EdgeS004G022082P00AtanH0 q11EdgeS004G022082P00AtanP6 q11EdgeS004G022082P00AtanSeries
    q11EdgeS004G022082P00AtanDown_exact q11EdgeS004G022082P00AtanUp_exact q11EdgeS004G022082P00AtanH0_exact q11EdgeS004G022082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P00AtanDown = N3.frac (-13099617937) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G022082P00AtanUp = N3.frac (-52398471747) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G022082P00AtanH0 = N3.frac (1218077996033839913297106258251749066256327110602887678090683341011369091605609020131388302048156529664331174466284979) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_88d1bdaff0ea886e
  have hBridge7 : q11EdgeS004G022082P00AtanP6 = N3.frac (25533100266143606243560901251136832801017114412740853277074354068045916130263193872573153094358220756996762661010708287681) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_522ac5d722819e9b
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-13099617937 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13099617936 rfl
  have hBridge11 : q11EdgeS004G022082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-13099617937 : Int) * (1218077996033839913297106258251749066256327110602887678090683341011369091605609020131388302048156529664331174466284979 : Int) * (((495 * 2 ^ 418 : Nat) : Int) : Int) = (-15956356365509904187213297950789566329954384057792970311912997406499618273324232049922128298222005113774545242146823112662068323 : Int) * 274877906944 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G022082P00AtanDown * q11EdgeS004G022082P00AtanH0) = N3.frac (-15956356365509904187213297950789566329954384057792970311912997406499618273324232049922128298222005113774545242146823112662068323) (((495 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G022082P00AtanDown) = N3.frac (13099617937) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-13099617937) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (13099617937 : Int) * (25533100266143606243560901251136832801017114412740853277074354068045916130263193872573153094358220756996762661010708287681 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (334473858233594258166015572781277796601573743805121302921048439432463201479593362984067768619502002131760510405107724834380583734097 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G022082P00AtanDown) * q11EdgeS004G022082P00AtanP6) = N3.frac (334473858233594258166015572781277796601573743805121302921048439432463201479593362984067768619502002131760510405107724834380583734097) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (334473858233594258166015572781277796601573743805121302921048439432463201479593362984067768619502002131760510405107724834380583734097 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (334473858233594258166015572781277796601573743805121302921048439432463201479593362984067768619502002131760510405107724834380583734097 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G022082P00AtanDown) * q11EdgeS004G022082P00AtanP6) / (13 : Rat)) = N3.frac (334473858233594258166015572781277796601573743805121302921048439432463201479593362984067768619502002131760510405107724834380583734097) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-15956356365509904187213297950789566329954384057792970311912997406499618273324232049922128298222005113774545242146823112662068323 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (334473858233594258166015572781277796601573743805121302921048439432463201479593362984067768619502002131760510405107724834380583734097 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-15673166597755197878880911547212515441257955137347249616321656270531517792165252591495981374617913735136631456001049534321825751461438316065635917554079 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G022082P00AtanDown * q11EdgeS004G022082P00AtanH0) - (((-q11EdgeS004G022082P00AtanDown) * q11EdgeS004G022082P00AtanP6) / (13 : Rat))) = N3.frac (-15673166597755197878880911547212515441257955137347249616321656270531517792165252591495981374617913735136631456001049534321825751461438316065635917554079) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-15956356365509904187213297950789566329954384057792970311912997406499618273324232049922128298222005113774545242146823112662068323 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (334473858233594258166015572781277796601573743805121302921048439432463201479593362984067768619502002131760510405107724834380583734097 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-15673166597755197547751791895954199856902538083882230980763649903461427900327297553357411909820484380909540522694067423878920450404790730028858020798049 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G022082P00AtanDown * q11EdgeS004G022082P00AtanH0) + (((-q11EdgeS004G022082P00AtanDown) * q11EdgeS004G022082P00AtanP6) / (13 : Rat))) = N3.frac (-15673166597755197547751791895954199856902538083882230980763649903461427900327297553357411909820484380909540522694067423878920450404790730028858020798049) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-52398471747 : Int) * 274877906944 - (-13099617937 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G022082P00AtanUp - q11EdgeS004G022082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-15673166597755197547751791895954199856902538083882230980763649903461427900327297553357411909820484380909540522694067423878920450404790730028858020798049 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 494 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-15673166597455856287537889154150366339861942296454027322778184833515098976696743068940790109077825858583584135853522986980595787684643839694129360871009 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G022082P00AtanDown * q11EdgeS004G022082P00AtanH0) + (((-q11EdgeS004G022082P00AtanDown) * q11EdgeS004G022082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G022082P00AtanUp - q11EdgeS004G022082P00AtanDown)) = N3.frac (-15673166597455856287537889154150366339861942296454027322778184833515098976696743068940790109077825858583584135853522986980595787684643839694129360871009) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G022082P00AtanSeries.lo = N3.frac (-15673166597755197878880911547212515441257955137347249616321656270531517792165252591495981374617913735136631456001049534321825751461438316065635917554079) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8fa8f9ff77dbd463
  have hBridge53 : q11EdgeS004G022082P00AtanSeries.hi = N3.frac (-15673166597455856287537889154150366339861942296454027322778184833515098976696743068940790109077825858583584135853522986980595787684643839694129360871009) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dca9259496f41da4
  have hInt54 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-15673166597755197878880911547212515441257955137347249616321656270531517792165252591495981374617913735136631456001049534321825751461438316065635917554079 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (-15673166597755197878880911547212515441257955137347249616321656270531517792165252591495981374617913735136631456001049534321825751461438316065635917554079 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G022082P00AtanDown * q11EdgeS004G022082P00AtanH0) - (((-q11EdgeS004G022082P00AtanDown) * q11EdgeS004G022082P00AtanP6) / (13 : Rat))) = q11EdgeS004G022082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-15673166597455856287537889154150366339861942296454027322778184833515098976696743068940790109077825858583584135853522986980595787684643839694129360871009 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (-15673166597455856287537889154150366339861942296454027322778184833515098976696743068940790109077825858583584135853522986980595787684643839694129360871009 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G022082P00AtanDown * q11EdgeS004G022082P00AtanH0) + (((-q11EdgeS004G022082P00AtanDown) * q11EdgeS004G022082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G022082P00AtanUp - q11EdgeS004G022082P00AtanDown)) = q11EdgeS004G022082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c62129b22f8d46ad : q11EdgeS004G022082P00AtanShifted.lo = N3.frac (13058357077506927323488607328739506897610507876126058620763784888313186120543693678758881615531528482042560292948350315201417153800272431421216403979551690133911758481) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G022082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a8ab0ecb4574182e : q11EdgeS004G022082P00AtanShifted.hi = N3.frac (2611671415507094952453919425444489065888802611176662735849601157154436675850407195345200781006361851392768347455939321384786080512574718349182044376706237806667813347) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G022082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P00AtanShifted_exact : atanS q11EdgeS004G022082P00AtanReduced = q11EdgeS004G022082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G022082P00AtanReduced q11EdgeS004G022082P00AtanRatio q11EdgeS004G022082P00AtanIndex q11EdgeS004G022082P00AtanSeries q11EdgeS004G022082P00AtanShifted
    q11EdgeS004G022082P00AtanIndex_exact q11EdgeS004G022082P00AtanRatio_exact q11EdgeS004G022082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G022082P00AtanSeries.lo = N3.frac (-15673166597755197878880911547212515441257955137347249616321656270531517792165252591495981374617913735136631456001049534321825751461438316065635917554079) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8fa8f9ff77dbd463
  have hBridge9 : q11EdgeS004G022082P00AtanSeries.hi = N3.frac (-15673166597455856287537889154150366339861942296454027322778184833515098976696743068940790109077825858583584135853522986980595787684643839694129360871009) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dca9259496f41da4
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((463647609000806116214 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (-15673166597755197878880911547212515441257955137347249616321656270531517792165252591495981374617913735136631456001049534321825751461438316065635917554079 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (13058357077506927323488607328739506897610507876126058620763784888313186120543693678758881615531528482042560292948350315201417153800272431421216403979551690133911758481 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G022082P00AtanSeries.lo) = N3.frac (13058357077506927323488607328739506897610507876126058620763784888313186120543693678758881615531528482042560292948350315201417153800272431421216403979551690133911758481) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : ((463647609000806116215 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (-15673166597455856287537889154150366339861942296454027322778184833515098976696743068940790109077825858583584135853522986980595787684643839694129360871009 : Int) * 1000000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (2611671415507094952453919425444489065888802611176662735849601157154436675850407195345200781006361851392768347455939321384786080512574718349182044376706237806667813347 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G022082P00AtanSeries.hi) = N3.frac (2611671415507094952453919425444489065888802611176662735849601157154436675850407195345200781006361851392768347455939321384786080512574718349182044376706237806667813347) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G022082P00AtanShifted.lo = N3.frac (13058357077506927323488607328739506897610507876126058620763784888313186120543693678758881615531528482042560292948350315201417153800272431421216403979551690133911758481) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c62129b22f8d46ad
  have hBridge21 : q11EdgeS004G022082P00AtanShifted.hi = N3.frac (2611671415507094952453919425444489065888802611176662735849601157154436675850407195345200781006361851392768347455939321384786080512574718349182044376706237806667813347) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a8ab0ecb4574182e
  have hInt22 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (13058357077506927323488607328739506897610507876126058620763784888313186120543693678758881615531528482042560292948350315201417153800272431421216403979551690133911758481 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (13058357077506927323488607328739506897610507876126058620763784888313186120543693678758881615531528482042560292948350315201417153800272431421216403979551690133911758481 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G022082P00AtanSeries.lo) = q11EdgeS004G022082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt27 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt28 : (2611671415507094952453919425444489065888802611176662735849601157154436675850407195345200781006361851392768347455939321384786080512574718349182044376706237806667813347 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (2611671415507094952453919425444489065888802611176662735849601157154436675850407195345200781006361851392768347455939321384786080512574718349182044376706237806667813347 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G022082P00AtanSeries.hi) = q11EdgeS004G022082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G022082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e81f3811d7488abf : q11EdgeS004G022082P00AtanPositive.lo = N3.frac (7249224362289112598979851839051274737035282398743903072773483833599272382478928789075833566876882795687226001511924976758868647193198607727216435552696209001246699037) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G022082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ac56f5624cf79304 : q11EdgeS004G022082P00AtanPositive.hi = N3.frac (36246121811474110433837190024374338757704765440458950306550798104893242681695007142058706273410516564025178403244202197660711846461143039728996368507274763561488750959) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G022082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P00AtanPositive_exact : atanP q11EdgeS004G022082P00AtanMagnitude = q11EdgeS004G022082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G022082P00AtanMagnitude q11EdgeS004G022082P00AtanReduced q11EdgeS004G022082P00AtanShifted q11EdgeS004G022082P00AtanPositive
    q11EdgeS004G022082P00AtanReduced_exact q11EdgeS004G022082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P00AtanMagnitude = N3.frac (3485419735688038693173) (1539915045650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1539915045650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1539915045649999999999 rfl
  have hInt7 : (1 : Int) * 1539915045650000000000 < (3485419735688038693173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1945504690038038693172 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G022082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G022082P00AtanShifted.lo = N3.frac (13058357077506927323488607328739506897610507876126058620763784888313186120543693678758881615531528482042560292948350315201417153800272431421216403979551690133911758481) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c62129b22f8d46ad
  have hBridge24 : q11EdgeS004G022082P00AtanShifted.hi = N3.frac (2611671415507094952453919425444489065888802611176662735849601157154436675850407195345200781006361851392768347455939321384786080512574718349182044376706237806667813347) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a8ab0ecb4574182e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt32 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) - (2611671415507094952453919425444489065888802611176662735849601157154436675850407195345200781006361851392768347455939321384786080512574718349182044376706237806667813347 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (7249224362289112598979851839051274737035282398743903072773483833599272382478928789075833566876882795687226001511924976758868647193198607727216435552696209001246699037 : Int) * 100000000000000000000 * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G022082P00AtanShifted.hi) = N3.frac (7249224362289112598979851839051274737035282398743903072773483833599272382478928789075833566876882795687226001511924976758868647193198607727216435552696209001246699037) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (13058357077506927323488607328739506897610507876126058620763784888313186120543693678758881615531528482042560292948350315201417153800272431421216403979551690133911758481 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (36246121811474110433837190024374338757704765440458950306550798104893242681695007142058706273410516564025178403244202197660711846461143039728996368507274763561488750959 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G022082P00AtanShifted.lo) = N3.frac (36246121811474110433837190024374338757704765440458950306550798104893242681695007142058706273410516564025178403244202197660711846461143039728996368507274763561488750959) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G022082P00AtanPositive.lo = N3.frac (7249224362289112598979851839051274737035282398743903072773483833599272382478928789075833566876882795687226001511924976758868647193198607727216435552696209001246699037) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e81f3811d7488abf
  have hBridge46 : q11EdgeS004G022082P00AtanPositive.hi = N3.frac (36246121811474110433837190024374338757704765440458950306550798104893242681695007142058706273410516564025178403244202197660711846461143039728996368507274763561488750959) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ac56f5624cf79304
  have hInt47 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (7249224362289112598979851839051274737035282398743903072773483833599272382478928789075833566876882795687226001511924976758868647193198607727216435552696209001246699037 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (7249224362289112598979851839051274737035282398743903072773483833599272382478928789075833566876882795687226001511924976758868647193198607727216435552696209001246699037 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G022082P00AtanShifted.hi) = q11EdgeS004G022082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (36246121811474110433837190024374338757704765440458950306550798104893242681695007142058706273410516564025178403244202197660711846461143039728996368507274763561488750959 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (36246121811474110433837190024374338757704765440458950306550798104893242681695007142058706273410516564025178403244202197660711846461143039728996368507274763561488750959 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G022082P00AtanShifted.lo) = q11EdgeS004G022082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G022082P00AtanValue_exact : atanI q11EdgeS004G022082P00AtanArgument = q11EdgeS004G022082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G022082P00AtanArgument q11EdgeS004G022082P00AtanMagnitude q11EdgeS004G022082P00AtanPositive q11EdgeS004G022082P00AtanValue
    q11EdgeS004G022082P00AtanMagnitude_exact q11EdgeS004G022082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P00AtanArgument = N3.frac (3485419735688038693173) (1539915045650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1539915045650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1539915045649999999999 rfl
  have hInt7 : (0 : Int) * 1539915045650000000000 ≤ (3485419735688038693173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3485419735688038693173 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G022082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G022082P00AtanPositive.lo = N3.frac (7249224362289112598979851839051274737035282398743903072773483833599272382478928789075833566876882795687226001511924976758868647193198607727216435552696209001246699037) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e81f3811d7488abf
  have hBridge10 : q11EdgeS004G022082P00AtanPositive.hi = N3.frac (36246121811474110433837190024374338757704765440458950306550798104893242681695007142058706273410516564025178403244202197660711846461143039728996368507274763561488750959) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ac56f5624cf79304
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1269681747093 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) ≤ (7249224362289112598979851839051274737035282398743903072773483833599272382478928789075833566876882795687226001511924976758868647193198607727216435552696209001246699037 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3671327305538048323475766941953515662409510153010779901215462100074251487358020815393368628573651121244166249498344531918285051965052167608944610185061271518641651712 rfl
  have hInt13 : (7249224362289112598979851839051274737035282398743903072773483833599272382478928789075833566876882795687226001511924976758868647193198607727216435552696209001246699037 : Int) * 1099511627776 < ((1269681747093 : Int)+1) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2606313919863017304318163737333679705556811424504560522465373848422394493674851611317309425555589764510048219803609098810529861627516618624173290614938728481358348287 rfl
  have hBridge14 : (rdn q11EdgeS004G022082P00AtanPositive.lo) = N3.frac (1269681747093) 1099511627776 := root129_rdn_cert (1269681747093 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1269681747095 : Int)-1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) < (36246121811474110433837190024374338757704765440458950306550798104893242681695007142058706273410516564025178403244202197660711846461143039728996368507274763561488750959 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18356671456165204031196256533695399609752176437732433674994891668321494580747889269365630906399012515440695128714561573501045746820677791077517205178027632843171037183 rfl
  have hInt17 : (36246121811474110433837190024374338757704765440458950306550798104893242681695007142058706273410516564025178403244202197660711846461143039728996368507274763561488750959 : Int) * 1099511627776 ≤ (1269681747095 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13031534670840124107773396862740577230079431449844268443409288074161735324416472864187759364247191913330377217795206580143028821142166140088072298821972367156828962816 rfl
  have hBridge18 : (rup q11EdgeS004G022082P00AtanPositive.hi) = N3.frac (1269681747095) 1099511627776 := root129_rup_cert (1269681747095 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G022082P00AtanValue.lo = N3.frac (1269681747093) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G022082P00AtanValue.hi = N3.frac (1269681747095) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1269681747093 : Int) * 1099511627776 = (1269681747093 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G022082P00AtanPositive.lo) = q11EdgeS004G022082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1269681747095 : Int) * 1099511627776 = (1269681747095 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G022082P00AtanPositive.hi) = q11EdgeS004G022082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G022082P00 : EV := ⟨⟨((368387787215 : Rat) / 1099511627776), ((368387787219 : Rat) / 1099511627776)⟩, ⟨((743378553251 : Rat) / 1099511627776), ((185844638313 : Rat) / 274877906944)⟩, ⟨((1269681747093 : Rat) / 1099511627776), ((1269681747095 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G022082P00AtU_exact : edge q11EdgeS004G022082P00U q11EdgeS004G022082Y = q11EdgeS004G022082P00 := by
  refine q11Edge082_exact q11EdgeS004G022082P00U q11EdgeS004G022082Y q11EdgeS004G022082P00LogArgument q11EdgeS004G022082P00AtanArgument q11EdgeS004G022082P00LogValue q11EdgeS004G022082P00AtanValue q11EdgeS004G022082P00
    q11EdgeS004G022082P00LogArgument_exact q11EdgeS004G022082P00AtanArgument_exact q11EdgeS004G022082P00LogValue_exact q11EdgeS004G022082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P00U = N3.frac (10456259207064116079519) (5813945009834792405000) := rfl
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
  have hInt18 : (0 : Int) * 5813945009834792405000 ≤ (10456259207064116079519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10456259207064116079519 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G022082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1162789001966958481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1162789001966958480 rfl
  have hInt22 : (0 : Int) * 1162789001966958481 ≤ (923949027390000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 923949027390000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G022082P00LogValue.lo = N3.frac (743378553251) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G022082P00LogValue.hi = N3.frac (185844638313) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (743378553251 : Int) * (1099511627776 : Int) = (743378553251 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P00LogValue.lo) = N3.frac (743378553251) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (185844638313 : Int) * (274877906944 : Int) = (185844638313 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P00LogValue.hi) = N3.frac (185844638313) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G022082P00AtanValue.lo = N3.frac (1269681747093) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G022082P00AtanValue.hi = N3.frac (1269681747095) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((743378553251 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-356133074525 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P00LogValue.lo) - (1 : Rat)) = N3.frac (-356133074525) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (255700005662544197042423673651200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10456259207064116079519 : Int) * (-356133074525 : Int) * (255700005662544197042423673651200 : Int) = (-148952789577683290328023634126139 : Int) * 5813945009834792405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P00LogValue.lo) - (1 : Rat))) = N3.frac (-148952789577683290328023634126139) (255700005662544197042423673651200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (923949027390000000 : Int) * (1269681747093 : Int) * (9988281471193132696969674752 : Int) = (9165009494698541483416171875 : Int) * 1162789001966958481 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G022082Y * q11EdgeS004G022082P00AtanValue.lo) = N3.frac (9165009494698541483416171875) (9988281471193132696969674752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (255700005662544197042423673651200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (255700005662544197042423673651200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-148952789577683290328023634126139 : Int) * 9988281471193132696969674752 + (9165009494698541483416171875 : Int) * 255700005662544197042423673651200) * (255700005662544197042423673651200 : Int) = (85671453486599371647430365873861 : Int) * 255700005662544197042423673651200 * 9988281471193132696969674752 := rfl
  have hBridge57 : ((q11EdgeS004G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P00AtanValue.lo)) = N3.frac (85671453486599371647430365873861) (255700005662544197042423673651200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((185844638313 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-89033268631 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P00LogValue.hi) - (1 : Rat)) = N3.frac (-89033268631) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1598125035390901231515147960320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10456259207064116079519 : Int) * (-89033268631 : Int) * (1598125035390901231515147960320000 : Int) = (-930954934857906499748381684268489 : Int) * 5813945009834792405000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P00LogValue.hi) - (1 : Rat))) = N3.frac (-930954934857906499748381684268489) (1598125035390901231515147960320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (923949027390000000 : Int) * (1269681747095 : Int) * (9988281471193132696969674752 : Int) = (9165009494712978186969140625 : Int) * 1162789001966958481 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G022082Y * q11EdgeS004G022082P00AtanValue.hi) = N3.frac (9165009494712978186969140625) (9988281471193132696969674752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1598125035390901231515147960320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1598125035390901231515147960320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-930954934857906499748381684268489 : Int) * 9988281471193132696969674752 + (9165009494712978186969140625 : Int) * 1598125035390901231515147960320000) * (1598125035390901231515147960320000 : Int) = (535446584296170010166680815731511 : Int) * 1598125035390901231515147960320000 * 9988281471193132696969674752 := rfl
  have hBridge77 : ((q11EdgeS004G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P00AtanValue.hi)) = N3.frac (535446584296170010166680815731511) (1598125035390901231515147960320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (255700005662544197042423673651200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (368387787215 : Int) * 255700005662544197042423673651200 ≤ (85671453486599371647430365873861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99118967247539732683281070555136 rfl
  have hInt80 : (85671453486599371647430365873861 : Int) * 1099511627776 < ((368387787215 : Int)+1) * 255700005662544197042423673651200 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156581038415004464359142603096063 rfl
  have hBridge81 : (rdn ((q11EdgeS004G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P00AtanValue.lo))) = N3.frac (368387787215) 1099511627776 := root129_rdn_cert (368387787215 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1598125035390901231515147960320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((368387787219 : Int)-1) * 1598125035390901231515147960320000 < (535446584296170010166680815731511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1239044832145210233834300596289535 rfl
  have hInt84 : (535446584296170010166680815731511 : Int) * 1099511627776 ≤ (368387787219 : Int) * 1598125035390901231515147960320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 359080203245690997680847364030464 rfl
  have hBridge85 : (rup ((q11EdgeS004G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P00AtanValue.hi))) = N3.frac (368387787219) 1099511627776 := root129_rup_cert (368387787219 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G022082P00.g.lo = N3.frac (368387787215) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (368387787215 : Int) * 1099511627776 = (368387787215 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P00AtanValue.lo))) = q11EdgeS004G022082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G022082P00.g.hi = N3.frac (368387787219) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (368387787219 : Int) * 1099511627776 = (368387787219 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P00AtanValue.hi))) = q11EdgeS004G022082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G022082P00.l.lo = N3.frac (743378553251) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (743378553251 : Int) * 1099511627776 = (743378553251 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P00LogValue.lo) = q11EdgeS004G022082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G022082P00.l.hi = N3.frac (185844638313) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (185844638313 : Int) * 274877906944 = (185844638313 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P00LogValue.hi) = q11EdgeS004G022082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G022082P00.a.lo = N3.frac (1269681747093) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1269681747093 : Int) * 1099511627776 = (1269681747093 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G022082P00AtanValue.lo = q11EdgeS004G022082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G022082P00.a.hi = N3.frac (1269681747095) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1269681747095 : Int) * 1099511627776 = (1269681747095 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G022082P00AtanValue.hi = q11EdgeS004G022082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G022082P00_exact : edge (q11EdgeS004G022082X - pinnedEdge 0) q11EdgeS004G022082Y = q11EdgeS004G022082P00 := by
  rw [q11EdgeS004G022082P00U_exact]
  exact q11EdgeS004G022082P00AtU_exact

end Li2Lean.P0.Q11Data
end
