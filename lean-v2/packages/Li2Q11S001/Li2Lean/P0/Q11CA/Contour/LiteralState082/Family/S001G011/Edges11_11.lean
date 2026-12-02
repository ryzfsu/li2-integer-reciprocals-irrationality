/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G011.Coordinates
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
def q11EdgeS001G011082F02U : Rat := ((24550350466340876217029 : Rat) / 5007809373708773605000)
def q11EdgeS001G011082F02LogArgument : Rat := ((602924473703494576653191151166364001909586841 : Rat) / 25078154723405459334410359353144696025000000)
def q11EdgeS001G011082F02AtanArgument : Rat := ((24550350466340876217029 : Rat) / 452510423450000000000)
theorem q11EdgeS001G011082F02U_exact : q11EdgeS001G011082X + frequencyEdge 2 = q11EdgeS001G011082F02U := by
  have hBridge1 : q11EdgeS001G011082X = N3.frac (12030827032068942204529) (5007809373708773605000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030827032068942204529 : Int) * 2 + (5 : Int) * 5007809373708773605000) * (5007809373708773605000 : Int) = (24550350466340876217029 : Int) * 5007809373708773605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G011082X + frequencyEdge 2) = N3.frac (24550350466340876217029) (5007809373708773605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G011082F02U = N3.frac (24550350466340876217029) (5007809373708773605000) := rfl
  have hInt9 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24550350466340876217029 : Int) * 5007809373708773605000 = (24550350466340876217029 : Int) * 5007809373708773605000 := rfl
  have hBridge12 : (q11EdgeS001G011082X + frequencyEdge 2) = q11EdgeS001G011082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G011082F02LogArgument_exact : q11EdgeS001G011082F02U ^ 2 + q11EdgeS001G011082Y ^ 2 = q11EdgeS001G011082F02LogArgument := by
  have hBridge1 : q11EdgeS001G011082F02U = N3.frac (24550350466340876217029) (5007809373708773605000) := rfl
  have hInt2 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24550350466340876217029 : Int) * (24550350466340876217029 : Int) * (25078154723405459334410359353144696025000000 : Int) = (602719708020163678343288651166364001909586841 : Int) * 5007809373708773605000 * 5007809373708773605000 := rfl
  have hBridge6 : (q11EdgeS001G011082F02U * q11EdgeS001G011082F02U) = N3.frac (602719708020163678343288651166364001909586841) (25078154723405459334410359353144696025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F02U ^ 2) = (q11EdgeS001G011082F02U * q11EdgeS001G011082F02U) := pow_two q11EdgeS001G011082F02U
  have hBridge8 : (q11EdgeS001G011082F02U ^ 2) = N3.frac (602719708020163678343288651166364001909586841) (25078154723405459334410359353144696025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
  have hInt10 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1003126188936218373376414374125787841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (90502084690000000 : Int) * (90502084690000000 : Int) * (1003126188936218373376414374125787841 : Int) = (8190627333235932396100000000000000 : Int) * 1001561874741754721 * 1001561874741754721 := rfl
  have hBridge14 : (q11EdgeS001G011082Y * q11EdgeS001G011082Y) = N3.frac (8190627333235932396100000000000000) (1003126188936218373376414374125787841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G011082Y ^ 2) = (q11EdgeS001G011082Y * q11EdgeS001G011082Y) := pow_two q11EdgeS001G011082Y
  have hBridge16 : (q11EdgeS001G011082Y ^ 2) = N3.frac (8190627333235932396100000000000000) (1003126188936218373376414374125787841) := hBridge15.trans hBridge14
  have hInt17 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1003126188936218373376414374125787841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((602719708020163678343288651166364001909586841 : Int) * 1003126188936218373376414374125787841 + (8190627333235932396100000000000000 : Int) * 25078154723405459334410359353144696025000000) * (25078154723405459334410359353144696025000000 : Int) = (602924473703494576653191151166364001909586841 : Int) * 25078154723405459334410359353144696025000000 * 1003126188936218373376414374125787841 := rfl
  have hBridge21 : ((q11EdgeS001G011082F02U ^ 2) + (q11EdgeS001G011082Y ^ 2)) = N3.frac (602924473703494576653191151166364001909586841) (25078154723405459334410359353144696025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G011082F02LogArgument = N3.frac (602924473703494576653191151166364001909586841) (25078154723405459334410359353144696025000000) := rfl
  have hInt23 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (602924473703494576653191151166364001909586841 : Int) * 25078154723405459334410359353144696025000000 = (602924473703494576653191151166364001909586841 : Int) * 25078154723405459334410359353144696025000000 := rfl
  have hBridge26 : ((q11EdgeS001G011082F02U ^ 2) + (q11EdgeS001G011082Y ^ 2)) = q11EdgeS001G011082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G011082F02AtanArgument_exact : q11EdgeS001G011082F02U / q11EdgeS001G011082Y = q11EdgeS001G011082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G011082F02U = N3.frac (24550350466340876217029) (5007809373708773605000) := rfl
  have hBridge2 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (90502084690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24550350466340876217029 : Int) * 1001561874741754721 * (452510423450000000000 : Int) = (24550350466340876217029 : Int) * 5007809373708773605000 * (90502084690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G011082F02U / q11EdgeS001G011082Y) = N3.frac (24550350466340876217029) (452510423450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G011082F02AtanArgument = N3.frac (24550350466340876217029) (452510423450000000000) := rfl
  have hInt10 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24550350466340876217029 : Int) * 452510423450000000000 = (24550350466340876217029 : Int) * 452510423450000000000 := rfl
  have hBridge13 : (q11EdgeS001G011082F02U / q11EdgeS001G011082Y) = q11EdgeS001G011082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G011082F02LogK : Int := 5
def q11EdgeS001G011082F02LogDown : Rat := ((103258829251 : Rat) / 137438953472)
def q11EdgeS001G011082F02LogUp : Rat := ((826070634009 : Rat) / 1099511627776)
def q11EdgeS001G011082F02LogY : Rat := ((-34180124221 : Rat) / 240697782723)
theorem q11EdgeS001G011082F02LogK_exact : logRed q11EdgeS001G011082F02LogArgument = q11EdgeS001G011082F02LogK := by
  have hBridge1 : q11EdgeS001G011082F02LogArgument = N3.frac (602924473703494576653191151166364001909586841) (25078154723405459334410359353144696025000000) := rfl
  have hInt2 : (25078154723405459334410359353144696025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9651329217113917696802754459556156240054761 : Int) * 602924473703494576653191151166364001909586841 + (-232035516685630435165944856219293187041226589 : Int) * 25078154723405459334410359353144696025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G011082F02LogArgument.num = (602924473703494576653191151166364001909586841 : Int) ∧ q11EdgeS001G011082F02LogArgument.den = (25078154723405459334410359353144696025000000 : Nat) := N3.canonical hInt2 (9651329217113917696802754459556156240054761) (-232035516685630435165944856219293187041226589) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 602924473703494576653191151166364001909586841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (602924473703494576653191151166364001909586841 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 602924473703494576653191151166364001909586841 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25078154723405459334410359353144696025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25078154723405459334410359353144696025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25078154723405459334410359353144696025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (401250475574487349350565749650315136400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (602924473703494576653191151166364001909586841 : Int) * 1 * (401250475574487349350565749650315136400000000 : Int) = (602924473703494576653191151166364001909586841 : Int) * 25078154723405459334410359353144696025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G011082F02LogArgument / pow2z (4 : Int)) = N3.frac (602924473703494576653191151166364001909586841) (401250475574487349350565749650315136400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (401250475574487349350565749650315136400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401250475574487349350565749650315136399999999 rfl
  have hInt41 : (4 : Int) * 401250475574487349350565749650315136400000000 < (602924473703494576653191151166364001909586841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203771518812534332557310454897831460128760522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G011082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G011082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G011082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 602924473703494576653191151166364001909586841 : Int) - (Nat.log2 25078154723405459334410359353144696025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G011082F02LogArgument (4) he hBridge42
theorem q11EdgeS001G011082F02LogDown_exact : rdn (q11EdgeS001G011082F02LogArgument / pow2z q11EdgeS001G011082F02LogK) = q11EdgeS001G011082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G011082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G011082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G011082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F02LogArgument = N3.frac (602924473703494576653191151166364001909586841) (25078154723405459334410359353144696025000000) := rfl
  have hInt10 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (802500951148974698701131499300630272800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (602924473703494576653191151166364001909586841 : Int) * 1 * (802500951148974698701131499300630272800000000 : Int) = (602924473703494576653191151166364001909586841 : Int) * 25078154723405459334410359353144696025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082F02LogArgument / pow2z q11EdgeS001G011082F02LogK) = N3.frac (602924473703494576653191151166364001909586841) (802500951148974698701131499300630272800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (802500951148974698701131499300630272800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826070634008 : Int) * 802500951148974698701131499300630272800000000 ≤ (602924473703494576653191151166364001909586841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60863740343737109556906673045402545139695616 rfl
  have hInt18 : (602924473703494576653191151166364001909586841 : Int) * 1099511627776 < ((826070634008 : Int)+1) * 802500951148974698701131499300630272800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 741637210805237589144224826255227727660304383 rfl
  have hBridge19 : (rdn (q11EdgeS001G011082F02LogArgument / pow2z q11EdgeS001G011082F02LogK)) = N3.frac (826070634008) 1099511627776 := root129_rdn_cert (826070634008 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G011082F02LogDown = N3.frac (103258829251) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826070634008 : Int) * 137438953472 = (103258829251 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G011082F02LogArgument / pow2z q11EdgeS001G011082F02LogK)) = q11EdgeS001G011082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G011082F02LogUp_exact : rup (q11EdgeS001G011082F02LogArgument / pow2z q11EdgeS001G011082F02LogK) = q11EdgeS001G011082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G011082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G011082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G011082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F02LogArgument = N3.frac (602924473703494576653191151166364001909586841) (25078154723405459334410359353144696025000000) := rfl
  have hInt10 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (802500951148974698701131499300630272800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (602924473703494576653191151166364001909586841 : Int) * 1 * (802500951148974698701131499300630272800000000 : Int) = (602924473703494576653191151166364001909586841 : Int) * 25078154723405459334410359353144696025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082F02LogArgument / pow2z q11EdgeS001G011082F02LogK) = N3.frac (602924473703494576653191151166364001909586841) (802500951148974698701131499300630272800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (802500951148974698701131499300630272800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826070634009 : Int)-1) * 802500951148974698701131499300630272800000000 < (602924473703494576653191151166364001909586841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60863740343737109556906673045402545139695615 rfl
  have hInt18 : (602924473703494576653191151166364001909586841 : Int) * 1099511627776 ≤ (826070634009 : Int) * 802500951148974698701131499300630272800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 741637210805237589144224826255227727660304384 rfl
  have hBridge19 : (rup (q11EdgeS001G011082F02LogArgument / pow2z q11EdgeS001G011082F02LogK)) = N3.frac (826070634009) 1099511627776 := root129_rup_cert (826070634009 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G011082F02LogUp = N3.frac (826070634009) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826070634009 : Int) * 1099511627776 = (826070634009 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G011082F02LogArgument / pow2z q11EdgeS001G011082F02LogK)) = q11EdgeS001G011082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G011082F02LogY_exact : logCoordinate q11EdgeS001G011082F02LogDown = q11EdgeS001G011082F02LogY := by
  have hBridge1 : q11EdgeS001G011082F02LogDown = N3.frac (103258829251) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((103258829251 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-34180124221 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS001G011082F02LogDown - (1 : Rat)) = N3.frac (-34180124221) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((103258829251 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (240697782723 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS001G011082F02LogDown + (1 : Rat)) = N3.frac (240697782723) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (240697782723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (240697782723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-34180124221 : Int) * 137438953472 * (240697782723 : Int) = (-34180124221 : Int) * 137438953472 * (240697782723 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G011082F02LogDown - (1 : Rat)) / (q11EdgeS001G011082F02LogDown + (1 : Rat))) = N3.frac (-34180124221) (240697782723) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G011082F02LogDown = ((q11EdgeS001G011082F02LogDown - (1 : Rat)) / (q11EdgeS001G011082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G011082F02LogDown = N3.frac (-34180124221) (240697782723) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G011082F02LogY = N3.frac (-34180124221) (240697782723) := rfl
  have hInt23 : (240697782723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (240697782723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-34180124221 : Int) * 240697782723 = (-34180124221 : Int) * 240697782723 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G011082F02LogDown = q11EdgeS001G011082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G011082F02LogH0 : Rat := ((84334527347886912931543611771357617450272445994097073129471503314863536404714389062161277424038305608523184252551076 : Rat) / 83764571477658411246083392785945033361887864295229671339211050920110007187765521676192743452879318321986165301129955)
def q11EdgeS001G011082F02LogH1 : Rat := ((487858591411532417833487051600644021850159266268889478547190020259673164112461040984152937081 : Rat) / 1445826537673801015529078397024214065789912112196313439351922078042611324199843270675183728395)
def q11EdgeS001G011082F02LogH2 : Rat := ((5064203505035449862776245001248696741965235677240664415640921506559776 : Rat) / 24955829656448060866283398056238157657167402843298019377502937310752755)
def q11EdgeS001G011082F02LogH3 : Rat := ((12503426917412053679433186775525910908082564045 : Rat) / 86150505280345542573753025961672125236713708319)
def q11EdgeS001G011082F02LogH4 : Rat := ((23992747285604466961244 : Rat) / 212429882895151230080673)
def q11EdgeS001G011082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G011082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G011082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G011082F02LogP1 : Rat := ((1168280891762990856841 : Rat) / 57935422607768517294729)
def q11EdgeS001G011082F02LogP2 : Rat := ((1364880242058529157692268898284963356499281 : Rat) / 3356513192740735424951416595909303580651183441)
def q11EdgeS001G011082F02LogP3 : Rat := ((1594563506341825263871792059999751614937149914301044756390431321 : Rat) / 194461010309984889867143361477180449276629113064659891253269641382489)
def q11EdgeS001G011082F02LogP4 : Rat := ((1862898075161749145833585933140674821506853377808267717701714905872012314943353516961 : Rat) / 11266180813042605315811000496292577136025289185945299527417574634098270058700077433832600481)
def q11EdgeS001G011082F02LogP5 : Rat := ((2176388224513527459788063312142521605133900647082671429890781243003286638551381999782713940535044216380201 : Rat) / 652710946579156451268182281448922337884840501001789646799047150026831224839731337736566832100358324586905184164649)
def q11EdgeS001G011082F02LogP6 : Rat := ((2542632775757136218514404274413352858628162621290689448027217764517605069661172220514956463865319459146286927682841968417805041 : Rat) / 37815084530780049632697559721240203298293058001831965740389609835468922530186808628787542129305943542938707479461167343412584579195835121)
theorem q11EdgeS001G011082F02LogH6_exact : hsum (q11EdgeS001G011082F02LogY ^ 2) 6 0 = q11EdgeS001G011082F02LogH6 := by
  have hBridge1 : q11EdgeS001G011082F02LogY = N3.frac (-34180124221) (240697782723) := rfl
  have hInt2 : (240697782723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240697782723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57935422607768517294729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34180124221 : Int) * (-34180124221 : Int) * (57935422607768517294729 : Int) = (1168280891762990856841 : Int) * 240697782723 * 240697782723 := rfl
  have hBridge6 : (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogY) = N3.frac (1168280891762990856841) (57935422607768517294729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F02LogY ^ 2) = (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogY) := pow_two q11EdgeS001G011082F02LogY
  have hBridge8 : (q11EdgeS001G011082F02LogY ^ 2) = N3.frac (1168280891762990856841) (57935422607768517294729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G011082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G011082F02LogH5_exact : hsum (q11EdgeS001G011082F02LogY ^ 2) 5 1 = q11EdgeS001G011082F02LogH5 := by
  have hBridge1 : q11EdgeS001G011082F02LogY = N3.frac (-34180124221) (240697782723) := rfl
  have hInt2 : (240697782723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240697782723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57935422607768517294729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34180124221 : Int) * (-34180124221 : Int) * (57935422607768517294729 : Int) = (1168280891762990856841 : Int) * 240697782723 * 240697782723 := rfl
  have hBridge6 : (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogY) = N3.frac (1168280891762990856841) (57935422607768517294729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F02LogY ^ 2) = (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogY) := pow_two q11EdgeS001G011082F02LogY
  have hBridge8 : (q11EdgeS001G011082F02LogY ^ 2) = N3.frac (1168280891762990856841) (57935422607768517294729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (57935422607768517294729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1168280891762990856841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 57935422607768517294729 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G011082F02LogY ^ 2) * q11EdgeS001G011082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G011082F02LogY ^ 2) * q11EdgeS001G011082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G011082F02LogY ^ 2) * q11EdgeS001G011082F02LogH6)) = q11EdgeS001G011082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082F02LogY ^ 2) 5 0 q11EdgeS001G011082F02LogH6 q11EdgeS001G011082F02LogH5 q11EdgeS001G011082F02LogH6_exact hBridge32
theorem q11EdgeS001G011082F02LogH4_exact : hsum (q11EdgeS001G011082F02LogY ^ 2) 4 2 = q11EdgeS001G011082F02LogH4 := by
  have hBridge1 : q11EdgeS001G011082F02LogY = N3.frac (-34180124221) (240697782723) := rfl
  have hInt2 : (240697782723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240697782723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57935422607768517294729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34180124221 : Int) * (-34180124221 : Int) * (57935422607768517294729 : Int) = (1168280891762990856841 : Int) * 240697782723 * 240697782723 := rfl
  have hBridge6 : (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogY) = N3.frac (1168280891762990856841) (57935422607768517294729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F02LogY ^ 2) = (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogY) := pow_two q11EdgeS001G011082F02LogY
  have hBridge8 : (q11EdgeS001G011082F02LogY ^ 2) = N3.frac (1168280891762990856841) (57935422607768517294729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F02LogH4 = N3.frac (23992747285604466961244) (212429882895151230080673) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (57935422607768517294729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (637289648685453690242019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1168280891762990856841 : Int) * (1 : Int) * (637289648685453690242019 : Int) = (1168280891762990856841 : Int) * 57935422607768517294729 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G011082F02LogY ^ 2) * q11EdgeS001G011082F02LogH5) = N3.frac (1168280891762990856841) (637289648685453690242019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (637289648685453690242019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (212429882895151230080673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 637289648685453690242019 + (1168280891762990856841 : Int) * 9) * (212429882895151230080673 : Int) = (23992747285604466961244 : Int) * 9 * 637289648685453690242019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G011082F02LogY ^ 2) * q11EdgeS001G011082F02LogH5)) = N3.frac (23992747285604466961244) (212429882895151230080673) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (212429882895151230080673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (212429882895151230080673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23992747285604466961244 : Int) * 212429882895151230080673 = (23992747285604466961244 : Int) * 212429882895151230080673 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G011082F02LogY ^ 2) * q11EdgeS001G011082F02LogH5)) = q11EdgeS001G011082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082F02LogY ^ 2) 4 1 q11EdgeS001G011082F02LogH5 q11EdgeS001G011082F02LogH4 q11EdgeS001G011082F02LogH5_exact hBridge32
theorem q11EdgeS001G011082F02LogH3_exact : hsum (q11EdgeS001G011082F02LogY ^ 2) 3 3 = q11EdgeS001G011082F02LogH3 := by
  have hBridge1 : q11EdgeS001G011082F02LogY = N3.frac (-34180124221) (240697782723) := rfl
  have hInt2 : (240697782723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240697782723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57935422607768517294729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34180124221 : Int) * (-34180124221 : Int) * (57935422607768517294729 : Int) = (1168280891762990856841 : Int) * 240697782723 * 240697782723 := rfl
  have hBridge6 : (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogY) = N3.frac (1168280891762990856841) (57935422607768517294729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F02LogY ^ 2) = (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogY) := pow_two q11EdgeS001G011082F02LogY
  have hBridge8 : (q11EdgeS001G011082F02LogY ^ 2) = N3.frac (1168280891762990856841) (57935422607768517294729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F02LogH3 = N3.frac (12503426917412053679433186775525910908082564045) (86150505280345542573753025961672125236713708319) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082F02LogH4 = N3.frac (23992747285604466961244) (212429882895151230080673) := rfl
  have hInt19 : (57935422607768517294729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (212429882895151230080673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12307215040049363224821860851667446462387672617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1168280891762990856841 : Int) * (23992747285604466961244 : Int) * (12307215040049363224821860851667446462387672617 : Int) = (28030268194670064944475131979780635099270204 : Int) * 57935422607768517294729 * 212429882895151230080673 := rfl
  have hBridge23 : ((q11EdgeS001G011082F02LogY ^ 2) * q11EdgeS001G011082F02LogH4) = N3.frac (28030268194670064944475131979780635099270204) (12307215040049363224821860851667446462387672617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12307215040049363224821860851667446462387672617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (86150505280345542573753025961672125236713708319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12307215040049363224821860851667446462387672617 + (28030268194670064944475131979780635099270204 : Int) * 7) * (86150505280345542573753025961672125236713708319 : Int) = (12503426917412053679433186775525910908082564045 : Int) * 7 * 12307215040049363224821860851667446462387672617 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G011082F02LogY ^ 2) * q11EdgeS001G011082F02LogH4)) = N3.frac (12503426917412053679433186775525910908082564045) (86150505280345542573753025961672125236713708319) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86150505280345542573753025961672125236713708319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86150505280345542573753025961672125236713708319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12503426917412053679433186775525910908082564045 : Int) * 86150505280345542573753025961672125236713708319 = (12503426917412053679433186775525910908082564045 : Int) * 86150505280345542573753025961672125236713708319 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G011082F02LogY ^ 2) * q11EdgeS001G011082F02LogH4)) = q11EdgeS001G011082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082F02LogY ^ 2) 3 2 q11EdgeS001G011082F02LogH4 q11EdgeS001G011082F02LogH3 q11EdgeS001G011082F02LogH4_exact hBridge32
theorem q11EdgeS001G011082F02LogH2_exact : hsum (q11EdgeS001G011082F02LogY ^ 2) 2 4 = q11EdgeS001G011082F02LogH2 := by
  have hBridge1 : q11EdgeS001G011082F02LogY = N3.frac (-34180124221) (240697782723) := rfl
  have hInt2 : (240697782723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240697782723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57935422607768517294729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34180124221 : Int) * (-34180124221 : Int) * (57935422607768517294729 : Int) = (1168280891762990856841 : Int) * 240697782723 * 240697782723 := rfl
  have hBridge6 : (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogY) = N3.frac (1168280891762990856841) (57935422607768517294729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F02LogY ^ 2) = (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogY) := pow_two q11EdgeS001G011082F02LogY
  have hBridge8 : (q11EdgeS001G011082F02LogY ^ 2) = N3.frac (1168280891762990856841) (57935422607768517294729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F02LogH2 = N3.frac (5064203505035449862776245001248696741965235677240664415640921506559776) (24955829656448060866283398056238157657167402843298019377502937310752755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082F02LogH3 = N3.frac (12503426917412053679433186775525910908082564045) (86150505280345542573753025961672125236713708319) := rfl
  have hInt19 : (57935422607768517294729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (86150505280345542573753025961672125236713708319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4991165931289612173256679611247631531433480568659603875500587462150551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1168280891762990856841 : Int) * (12503426917412053679433186775525910908082564045 : Int) * (4991165931289612173256679611247631531433480568659603875500587462150551 : Int) = (14607514749167537903913078000213042106351021716212108028066808881845 : Int) * 57935422607768517294729 * 86150505280345542573753025961672125236713708319 := rfl
  have hBridge23 : ((q11EdgeS001G011082F02LogY ^ 2) * q11EdgeS001G011082F02LogH3) = N3.frac (14607514749167537903913078000213042106351021716212108028066808881845) (4991165931289612173256679611247631531433480568659603875500587462150551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4991165931289612173256679611247631531433480568659603875500587462150551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24955829656448060866283398056238157657167402843298019377502937310752755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4991165931289612173256679611247631531433480568659603875500587462150551 + (14607514749167537903913078000213042106351021716212108028066808881845 : Int) * 5) * (24955829656448060866283398056238157657167402843298019377502937310752755 : Int) = (5064203505035449862776245001248696741965235677240664415640921506559776 : Int) * 5 * 4991165931289612173256679611247631531433480568659603875500587462150551 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G011082F02LogY ^ 2) * q11EdgeS001G011082F02LogH3)) = N3.frac (5064203505035449862776245001248696741965235677240664415640921506559776) (24955829656448060866283398056238157657167402843298019377502937310752755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24955829656448060866283398056238157657167402843298019377502937310752755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24955829656448060866283398056238157657167402843298019377502937310752755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5064203505035449862776245001248696741965235677240664415640921506559776 : Int) * 24955829656448060866283398056238157657167402843298019377502937310752755 = (5064203505035449862776245001248696741965235677240664415640921506559776 : Int) * 24955829656448060866283398056238157657167402843298019377502937310752755 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G011082F02LogY ^ 2) * q11EdgeS001G011082F02LogH3)) = q11EdgeS001G011082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082F02LogY ^ 2) 2 3 q11EdgeS001G011082F02LogH3 q11EdgeS001G011082F02LogH2 q11EdgeS001G011082F02LogH3_exact hBridge32
theorem q11EdgeS001G011082F02LogH1_exact : hsum (q11EdgeS001G011082F02LogY ^ 2) 1 5 = q11EdgeS001G011082F02LogH1 := by
  have hBridge1 : q11EdgeS001G011082F02LogY = N3.frac (-34180124221) (240697782723) := rfl
  have hInt2 : (240697782723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240697782723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57935422607768517294729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34180124221 : Int) * (-34180124221 : Int) * (57935422607768517294729 : Int) = (1168280891762990856841 : Int) * 240697782723 * 240697782723 := rfl
  have hBridge6 : (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogY) = N3.frac (1168280891762990856841) (57935422607768517294729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F02LogY ^ 2) = (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogY) := pow_two q11EdgeS001G011082F02LogY
  have hBridge8 : (q11EdgeS001G011082F02LogY ^ 2) = N3.frac (1168280891762990856841) (57935422607768517294729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F02LogH1 = N3.frac (487858591411532417833487051600644021850159266268889478547190020259673164112461040984152937081) (1445826537673801015529078397024214065789912112196313439351922078042611324199843270675183728395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082F02LogH2 = N3.frac (5064203505035449862776245001248696741965235677240664415640921506559776) (24955829656448060866283398056238157657167402843298019377502937310752755) := rfl
  have hInt19 : (57935422607768517294729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24955829656448060866283398056238157657167402843298019377502937310752755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1445826537673801015529078397024214065789912112196313439351922078042611324199843270675183728395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1168280891762990856841 : Int) * (5064203505035449862776245001248696741965235677240664415640921506559776 : Int) * (1445826537673801015529078397024214065789912112196313439351922078042611324199843270675183728395 : Int) = (5916412186932079323794252592572666586855228870118332096549327578802722712513284092425027616 : Int) * 57935422607768517294729 * 24955829656448060866283398056238157657167402843298019377502937310752755 := rfl
  have hBridge23 : ((q11EdgeS001G011082F02LogY ^ 2) * q11EdgeS001G011082F02LogH2) = N3.frac (5916412186932079323794252592572666586855228870118332096549327578802722712513284092425027616) (1445826537673801015529078397024214065789912112196313439351922078042611324199843270675183728395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1445826537673801015529078397024214065789912112196313439351922078042611324199843270675183728395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1445826537673801015529078397024214065789912112196313439351922078042611324199843270675183728395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1445826537673801015529078397024214065789912112196313439351922078042611324199843270675183728395 + (5916412186932079323794252592572666586855228870118332096549327578802722712513284092425027616 : Int) * 3) * (1445826537673801015529078397024214065789912112196313439351922078042611324199843270675183728395 : Int) = (487858591411532417833487051600644021850159266268889478547190020259673164112461040984152937081 : Int) * 3 * 1445826537673801015529078397024214065789912112196313439351922078042611324199843270675183728395 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G011082F02LogY ^ 2) * q11EdgeS001G011082F02LogH2)) = N3.frac (487858591411532417833487051600644021850159266268889478547190020259673164112461040984152937081) (1445826537673801015529078397024214065789912112196313439351922078042611324199843270675183728395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1445826537673801015529078397024214065789912112196313439351922078042611324199843270675183728395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1445826537673801015529078397024214065789912112196313439351922078042611324199843270675183728395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (487858591411532417833487051600644021850159266268889478547190020259673164112461040984152937081 : Int) * 1445826537673801015529078397024214065789912112196313439351922078042611324199843270675183728395 = (487858591411532417833487051600644021850159266268889478547190020259673164112461040984152937081 : Int) * 1445826537673801015529078397024214065789912112196313439351922078042611324199843270675183728395 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G011082F02LogY ^ 2) * q11EdgeS001G011082F02LogH2)) = q11EdgeS001G011082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082F02LogY ^ 2) 1 4 q11EdgeS001G011082F02LogH2 q11EdgeS001G011082F02LogH1 q11EdgeS001G011082F02LogH2_exact hBridge32
theorem q11EdgeS001G011082F02LogH0_exact : hsum (q11EdgeS001G011082F02LogY ^ 2) 0 6 = q11EdgeS001G011082F02LogH0 := by
  have hBridge1 : q11EdgeS001G011082F02LogY = N3.frac (-34180124221) (240697782723) := rfl
  have hInt2 : (240697782723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240697782723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57935422607768517294729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34180124221 : Int) * (-34180124221 : Int) * (57935422607768517294729 : Int) = (1168280891762990856841 : Int) * 240697782723 * 240697782723 := rfl
  have hBridge6 : (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogY) = N3.frac (1168280891762990856841) (57935422607768517294729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F02LogY ^ 2) = (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogY) := pow_two q11EdgeS001G011082F02LogY
  have hBridge8 : (q11EdgeS001G011082F02LogY ^ 2) = N3.frac (1168280891762990856841) (57935422607768517294729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F02LogH0 = N3.frac (84334527347886912931543611771357617450272445994097073129471503314863536404714389062161277424038305608523184252551076) (83764571477658411246083392785945033361887864295229671339211050920110007187765521676192743452879318321986165301129955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082F02LogH1 = N3.frac (487858591411532417833487051600644021850159266268889478547190020259673164112461040984152937081) (1445826537673801015529078397024214065789912112196313439351922078042611324199843270675183728395) := rfl
  have hInt19 : (57935422607768517294729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1445826537673801015529078397024214065789912112196313439351922078042611324199843270675183728395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83764571477658411246083392785945033361887864295229671339211050920110007187765521676192743452879318321986165301129955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1168280891762990856841 : Int) * (487858591411532417833487051600644021850159266268889478547190020259673164112461040984152937081 : Int) * (83764571477658411246083392785945033361887864295229671339211050920110007187765521676192743452879318321986165301129955 : Int) = (569955870228501685460218985412584088384581698867401790260452394753529216948867385968533971158987286537018951421121 : Int) * 57935422607768517294729 * 1445826537673801015529078397024214065789912112196313439351922078042611324199843270675183728395 := rfl
  have hBridge23 : ((q11EdgeS001G011082F02LogY ^ 2) * q11EdgeS001G011082F02LogH1) = N3.frac (569955870228501685460218985412584088384581698867401790260452394753529216948867385968533971158987286537018951421121) (83764571477658411246083392785945033361887864295229671339211050920110007187765521676192743452879318321986165301129955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83764571477658411246083392785945033361887864295229671339211050920110007187765521676192743452879318321986165301129955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83764571477658411246083392785945033361887864295229671339211050920110007187765521676192743452879318321986165301129955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83764571477658411246083392785945033361887864295229671339211050920110007187765521676192743452879318321986165301129955 + (569955870228501685460218985412584088384581698867401790260452394753529216948867385968533971158987286537018951421121 : Int) * 1) * (83764571477658411246083392785945033361887864295229671339211050920110007187765521676192743452879318321986165301129955 : Int) = (84334527347886912931543611771357617450272445994097073129471503314863536404714389062161277424038305608523184252551076 : Int) * 1 * 83764571477658411246083392785945033361887864295229671339211050920110007187765521676192743452879318321986165301129955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G011082F02LogY ^ 2) * q11EdgeS001G011082F02LogH1)) = N3.frac (84334527347886912931543611771357617450272445994097073129471503314863536404714389062161277424038305608523184252551076) (83764571477658411246083392785945033361887864295229671339211050920110007187765521676192743452879318321986165301129955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83764571477658411246083392785945033361887864295229671339211050920110007187765521676192743452879318321986165301129955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83764571477658411246083392785945033361887864295229671339211050920110007187765521676192743452879318321986165301129955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (84334527347886912931543611771357617450272445994097073129471503314863536404714389062161277424038305608523184252551076 : Int) * 83764571477658411246083392785945033361887864295229671339211050920110007187765521676192743452879318321986165301129955 = (84334527347886912931543611771357617450272445994097073129471503314863536404714389062161277424038305608523184252551076 : Int) * 83764571477658411246083392785945033361887864295229671339211050920110007187765521676192743452879318321986165301129955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G011082F02LogY ^ 2) * q11EdgeS001G011082F02LogH1)) = q11EdgeS001G011082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082F02LogY ^ 2) 0 5 q11EdgeS001G011082F02LogH1 q11EdgeS001G011082F02LogH0 q11EdgeS001G011082F02LogH1_exact hBridge32
theorem q11EdgeS001G011082F02LogP0_exact : (q11EdgeS001G011082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G011082F02LogP0 := by
  have hBridge1 : q11EdgeS001G011082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G011082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G011082F02LogP1_exact : (q11EdgeS001G011082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G011082F02LogP1 := by
  have hBridge1 : q11EdgeS001G011082F02LogP1 = N3.frac (1168280891762990856841) (57935422607768517294729) := rfl
  have hBridge2 : q11EdgeS001G011082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G011082F02LogY = N3.frac (-34180124221) (240697782723) := rfl
  have hInt4 : (240697782723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240697782723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57935422607768517294729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34180124221 : Int) * (-34180124221 : Int) * (57935422607768517294729 : Int) = (1168280891762990856841 : Int) * 240697782723 * 240697782723 := rfl
  have hBridge8 : (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogY) = N3.frac (1168280891762990856841) (57935422607768517294729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F02LogY ^ 2) = (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogY) := pow_two q11EdgeS001G011082F02LogY
  have hBridge10 : (q11EdgeS001G011082F02LogY ^ 2) = N3.frac (1168280891762990856841) (57935422607768517294729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57935422607768517294729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57935422607768517294729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1168280891762990856841 : Int) * (57935422607768517294729 : Int) = (1168280891762990856841 : Int) * 1 * 57935422607768517294729 := rfl
  have hBridge15 : (q11EdgeS001G011082F02LogP0 * (q11EdgeS001G011082F02LogY ^ 2)) = N3.frac (1168280891762990856841) (57935422607768517294729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57935422607768517294729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57935422607768517294729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1168280891762990856841 : Int) * 57935422607768517294729 = (1168280891762990856841 : Int) * 57935422607768517294729 := rfl
  have hBridge19 : (q11EdgeS001G011082F02LogP0 * (q11EdgeS001G011082F02LogY ^ 2)) = q11EdgeS001G011082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F02LogY ^ 2) 0 q11EdgeS001G011082F02LogP0 q11EdgeS001G011082F02LogP1 q11EdgeS001G011082F02LogP0_exact hBridge19
theorem q11EdgeS001G011082F02LogP2_exact : (q11EdgeS001G011082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G011082F02LogP2 := by
  have hBridge1 : q11EdgeS001G011082F02LogP2 = N3.frac (1364880242058529157692268898284963356499281) (3356513192740735424951416595909303580651183441) := rfl
  have hBridge2 : q11EdgeS001G011082F02LogP1 = N3.frac (1168280891762990856841) (57935422607768517294729) := rfl
  have hBridge3 : q11EdgeS001G011082F02LogY = N3.frac (-34180124221) (240697782723) := rfl
  have hInt4 : (240697782723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240697782723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57935422607768517294729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34180124221 : Int) * (-34180124221 : Int) * (57935422607768517294729 : Int) = (1168280891762990856841 : Int) * 240697782723 * 240697782723 := rfl
  have hBridge8 : (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogY) = N3.frac (1168280891762990856841) (57935422607768517294729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F02LogY ^ 2) = (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogY) := pow_two q11EdgeS001G011082F02LogY
  have hBridge10 : (q11EdgeS001G011082F02LogY ^ 2) = N3.frac (1168280891762990856841) (57935422607768517294729) := hBridge9.trans hBridge8
  have hInt11 : (57935422607768517294729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57935422607768517294729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3356513192740735424951416595909303580651183441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1168280891762990856841 : Int) * (1168280891762990856841 : Int) * (3356513192740735424951416595909303580651183441 : Int) = (1364880242058529157692268898284963356499281 : Int) * 57935422607768517294729 * 57935422607768517294729 := rfl
  have hBridge15 : (q11EdgeS001G011082F02LogP1 * (q11EdgeS001G011082F02LogY ^ 2)) = N3.frac (1364880242058529157692268898284963356499281) (3356513192740735424951416595909303580651183441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3356513192740735424951416595909303580651183441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3356513192740735424951416595909303580651183441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1364880242058529157692268898284963356499281 : Int) * 3356513192740735424951416595909303580651183441 = (1364880242058529157692268898284963356499281 : Int) * 3356513192740735424951416595909303580651183441 := rfl
  have hBridge19 : (q11EdgeS001G011082F02LogP1 * (q11EdgeS001G011082F02LogY ^ 2)) = q11EdgeS001G011082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F02LogY ^ 2) 1 q11EdgeS001G011082F02LogP1 q11EdgeS001G011082F02LogP2 q11EdgeS001G011082F02LogP1_exact hBridge19
theorem q11EdgeS001G011082F02LogP3_exact : (q11EdgeS001G011082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G011082F02LogP3 := by
  have hBridge1 : q11EdgeS001G011082F02LogP3 = N3.frac (1594563506341825263871792059999751614937149914301044756390431321) (194461010309984889867143361477180449276629113064659891253269641382489) := rfl
  have hBridge2 : q11EdgeS001G011082F02LogP2 = N3.frac (1364880242058529157692268898284963356499281) (3356513192740735424951416595909303580651183441) := rfl
  have hBridge3 : q11EdgeS001G011082F02LogY = N3.frac (-34180124221) (240697782723) := rfl
  have hInt4 : (240697782723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240697782723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57935422607768517294729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34180124221 : Int) * (-34180124221 : Int) * (57935422607768517294729 : Int) = (1168280891762990856841 : Int) * 240697782723 * 240697782723 := rfl
  have hBridge8 : (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogY) = N3.frac (1168280891762990856841) (57935422607768517294729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F02LogY ^ 2) = (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogY) := pow_two q11EdgeS001G011082F02LogY
  have hBridge10 : (q11EdgeS001G011082F02LogY ^ 2) = N3.frac (1168280891762990856841) (57935422607768517294729) := hBridge9.trans hBridge8
  have hInt11 : (3356513192740735424951416595909303580651183441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57935422607768517294729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (194461010309984889867143361477180449276629113064659891253269641382489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1364880242058529157692268898284963356499281 : Int) * (1168280891762990856841 : Int) * (194461010309984889867143361477180449276629113064659891253269641382489 : Int) = (1594563506341825263871792059999751614937149914301044756390431321 : Int) * 3356513192740735424951416595909303580651183441 * 57935422607768517294729 := rfl
  have hBridge15 : (q11EdgeS001G011082F02LogP2 * (q11EdgeS001G011082F02LogY ^ 2)) = N3.frac (1594563506341825263871792059999751614937149914301044756390431321) (194461010309984889867143361477180449276629113064659891253269641382489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (194461010309984889867143361477180449276629113064659891253269641382489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (194461010309984889867143361477180449276629113064659891253269641382489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1594563506341825263871792059999751614937149914301044756390431321 : Int) * 194461010309984889867143361477180449276629113064659891253269641382489 = (1594563506341825263871792059999751614937149914301044756390431321 : Int) * 194461010309984889867143361477180449276629113064659891253269641382489 := rfl
  have hBridge19 : (q11EdgeS001G011082F02LogP2 * (q11EdgeS001G011082F02LogY ^ 2)) = q11EdgeS001G011082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F02LogY ^ 2) 2 q11EdgeS001G011082F02LogP2 q11EdgeS001G011082F02LogP3 q11EdgeS001G011082F02LogP2_exact hBridge19
theorem q11EdgeS001G011082F02LogP4_exact : (q11EdgeS001G011082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G011082F02LogP4 := by
  have hBridge1 : q11EdgeS001G011082F02LogP4 = N3.frac (1862898075161749145833585933140674821506853377808267717701714905872012314943353516961) (11266180813042605315811000496292577136025289185945299527417574634098270058700077433832600481) := rfl
  have hBridge2 : q11EdgeS001G011082F02LogP3 = N3.frac (1594563506341825263871792059999751614937149914301044756390431321) (194461010309984889867143361477180449276629113064659891253269641382489) := rfl
  have hBridge3 : q11EdgeS001G011082F02LogY = N3.frac (-34180124221) (240697782723) := rfl
  have hInt4 : (240697782723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240697782723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57935422607768517294729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34180124221 : Int) * (-34180124221 : Int) * (57935422607768517294729 : Int) = (1168280891762990856841 : Int) * 240697782723 * 240697782723 := rfl
  have hBridge8 : (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogY) = N3.frac (1168280891762990856841) (57935422607768517294729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F02LogY ^ 2) = (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogY) := pow_two q11EdgeS001G011082F02LogY
  have hBridge10 : (q11EdgeS001G011082F02LogY ^ 2) = N3.frac (1168280891762990856841) (57935422607768517294729) := hBridge9.trans hBridge8
  have hInt11 : (194461010309984889867143361477180449276629113064659891253269641382489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57935422607768517294729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11266180813042605315811000496292577136025289185945299527417574634098270058700077433832600481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1594563506341825263871792059999751614937149914301044756390431321 : Int) * (1168280891762990856841 : Int) * (11266180813042605315811000496292577136025289185945299527417574634098270058700077433832600481 : Int) = (1862898075161749145833585933140674821506853377808267717701714905872012314943353516961 : Int) * 194461010309984889867143361477180449276629113064659891253269641382489 * 57935422607768517294729 := rfl
  have hBridge15 : (q11EdgeS001G011082F02LogP3 * (q11EdgeS001G011082F02LogY ^ 2)) = N3.frac (1862898075161749145833585933140674821506853377808267717701714905872012314943353516961) (11266180813042605315811000496292577136025289185945299527417574634098270058700077433832600481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11266180813042605315811000496292577136025289185945299527417574634098270058700077433832600481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11266180813042605315811000496292577136025289185945299527417574634098270058700077433832600481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1862898075161749145833585933140674821506853377808267717701714905872012314943353516961 : Int) * 11266180813042605315811000496292577136025289185945299527417574634098270058700077433832600481 = (1862898075161749145833585933140674821506853377808267717701714905872012314943353516961 : Int) * 11266180813042605315811000496292577136025289185945299527417574634098270058700077433832600481 := rfl
  have hBridge19 : (q11EdgeS001G011082F02LogP3 * (q11EdgeS001G011082F02LogY ^ 2)) = q11EdgeS001G011082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F02LogY ^ 2) 3 q11EdgeS001G011082F02LogP3 q11EdgeS001G011082F02LogP4 q11EdgeS001G011082F02LogP3_exact hBridge19
theorem q11EdgeS001G011082F02LogP5_exact : (q11EdgeS001G011082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G011082F02LogP5 := by
  have hBridge1 : q11EdgeS001G011082F02LogP5 = N3.frac (2176388224513527459788063312142521605133900647082671429890781243003286638551381999782713940535044216380201) (652710946579156451268182281448922337884840501001789646799047150026831224839731337736566832100358324586905184164649) := rfl
  have hBridge2 : q11EdgeS001G011082F02LogP4 = N3.frac (1862898075161749145833585933140674821506853377808267717701714905872012314943353516961) (11266180813042605315811000496292577136025289185945299527417574634098270058700077433832600481) := rfl
  have hBridge3 : q11EdgeS001G011082F02LogY = N3.frac (-34180124221) (240697782723) := rfl
  have hInt4 : (240697782723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240697782723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57935422607768517294729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34180124221 : Int) * (-34180124221 : Int) * (57935422607768517294729 : Int) = (1168280891762990856841 : Int) * 240697782723 * 240697782723 := rfl
  have hBridge8 : (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogY) = N3.frac (1168280891762990856841) (57935422607768517294729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F02LogY ^ 2) = (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogY) := pow_two q11EdgeS001G011082F02LogY
  have hBridge10 : (q11EdgeS001G011082F02LogY ^ 2) = N3.frac (1168280891762990856841) (57935422607768517294729) := hBridge9.trans hBridge8
  have hInt11 : (11266180813042605315811000496292577136025289185945299527417574634098270058700077433832600481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57935422607768517294729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (652710946579156451268182281448922337884840501001789646799047150026831224839731337736566832100358324586905184164649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1862898075161749145833585933140674821506853377808267717701714905872012314943353516961 : Int) * (1168280891762990856841 : Int) * (652710946579156451268182281448922337884840501001789646799047150026831224839731337736566832100358324586905184164649 : Int) = (2176388224513527459788063312142521605133900647082671429890781243003286638551381999782713940535044216380201 : Int) * 11266180813042605315811000496292577136025289185945299527417574634098270058700077433832600481 * 57935422607768517294729 := rfl
  have hBridge15 : (q11EdgeS001G011082F02LogP4 * (q11EdgeS001G011082F02LogY ^ 2)) = N3.frac (2176388224513527459788063312142521605133900647082671429890781243003286638551381999782713940535044216380201) (652710946579156451268182281448922337884840501001789646799047150026831224839731337736566832100358324586905184164649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (652710946579156451268182281448922337884840501001789646799047150026831224839731337736566832100358324586905184164649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (652710946579156451268182281448922337884840501001789646799047150026831224839731337736566832100358324586905184164649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2176388224513527459788063312142521605133900647082671429890781243003286638551381999782713940535044216380201 : Int) * 652710946579156451268182281448922337884840501001789646799047150026831224839731337736566832100358324586905184164649 = (2176388224513527459788063312142521605133900647082671429890781243003286638551381999782713940535044216380201 : Int) * 652710946579156451268182281448922337884840501001789646799047150026831224839731337736566832100358324586905184164649 := rfl
  have hBridge19 : (q11EdgeS001G011082F02LogP4 * (q11EdgeS001G011082F02LogY ^ 2)) = q11EdgeS001G011082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F02LogY ^ 2) 4 q11EdgeS001G011082F02LogP4 q11EdgeS001G011082F02LogP5 q11EdgeS001G011082F02LogP4_exact hBridge19
theorem q11EdgeS001G011082F02LogP6_exact : (q11EdgeS001G011082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G011082F02LogP6 := by
  have hBridge1 : q11EdgeS001G011082F02LogP6 = N3.frac (2542632775757136218514404274413352858628162621290689448027217764517605069661172220514956463865319459146286927682841968417805041) (37815084530780049632697559721240203298293058001831965740389609835468922530186808628787542129305943542938707479461167343412584579195835121) := rfl
  have hBridge2 : q11EdgeS001G011082F02LogP5 = N3.frac (2176388224513527459788063312142521605133900647082671429890781243003286638551381999782713940535044216380201) (652710946579156451268182281448922337884840501001789646799047150026831224839731337736566832100358324586905184164649) := rfl
  have hBridge3 : q11EdgeS001G011082F02LogY = N3.frac (-34180124221) (240697782723) := rfl
  have hInt4 : (240697782723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240697782723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57935422607768517294729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34180124221 : Int) * (-34180124221 : Int) * (57935422607768517294729 : Int) = (1168280891762990856841 : Int) * 240697782723 * 240697782723 := rfl
  have hBridge8 : (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogY) = N3.frac (1168280891762990856841) (57935422607768517294729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F02LogY ^ 2) = (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogY) := pow_two q11EdgeS001G011082F02LogY
  have hBridge10 : (q11EdgeS001G011082F02LogY ^ 2) = N3.frac (1168280891762990856841) (57935422607768517294729) := hBridge9.trans hBridge8
  have hInt11 : (652710946579156451268182281448922337884840501001789646799047150026831224839731337736566832100358324586905184164649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57935422607768517294729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37815084530780049632697559721240203298293058001831965740389609835468922530186808628787542129305943542938707479461167343412584579195835121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2176388224513527459788063312142521605133900647082671429890781243003286638551381999782713940535044216380201 : Int) * (1168280891762990856841 : Int) * (37815084530780049632697559721240203298293058001831965740389609835468922530186808628787542129305943542938707479461167343412584579195835121 : Int) = (2542632775757136218514404274413352858628162621290689448027217764517605069661172220514956463865319459146286927682841968417805041 : Int) * 652710946579156451268182281448922337884840501001789646799047150026831224839731337736566832100358324586905184164649 * 57935422607768517294729 := rfl
  have hBridge15 : (q11EdgeS001G011082F02LogP5 * (q11EdgeS001G011082F02LogY ^ 2)) = N3.frac (2542632775757136218514404274413352858628162621290689448027217764517605069661172220514956463865319459146286927682841968417805041) (37815084530780049632697559721240203298293058001831965740389609835468922530186808628787542129305943542938707479461167343412584579195835121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37815084530780049632697559721240203298293058001831965740389609835468922530186808628787542129305943542938707479461167343412584579195835121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37815084530780049632697559721240203298293058001831965740389609835468922530186808628787542129305943542938707479461167343412584579195835121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2542632775757136218514404274413352858628162621290689448027217764517605069661172220514956463865319459146286927682841968417805041 : Int) * 37815084530780049632697559721240203298293058001831965740389609835468922530186808628787542129305943542938707479461167343412584579195835121 = (2542632775757136218514404274413352858628162621290689448027217764517605069661172220514956463865319459146286927682841968417805041 : Int) * 37815084530780049632697559721240203298293058001831965740389609835468922530186808628787542129305943542938707479461167343412584579195835121 := rfl
  have hBridge19 : (q11EdgeS001G011082F02LogP5 * (q11EdgeS001G011082F02LogY ^ 2)) = q11EdgeS001G011082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F02LogY ^ 2) 5 q11EdgeS001G011082F02LogP5 q11EdgeS001G011082F02LogP6 q11EdgeS001G011082F02LogP5_exact hBridge19
def q11EdgeS001G011082F02LogPositive : QI := ⟨((3496221357115 : Rat) / 1099511627776), ((437027669645 : Rat) / 137438953472)⟩
theorem q11EdgeS001G011082F02LogPositive_exact : logPos q11EdgeS001G011082F02LogArgument q11EdgeS001G011082F02LogK = q11EdgeS001G011082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G011082F02LogArgument q11EdgeS001G011082F02LogK q11EdgeS001G011082F02LogDown q11EdgeS001G011082F02LogUp q11EdgeS001G011082F02LogY q11EdgeS001G011082F02LogH0 q11EdgeS001G011082F02LogP6 q11EdgeS001G011082F02LogPositive
    q11EdgeS001G011082F02LogDown_exact q11EdgeS001G011082F02LogUp_exact q11EdgeS001G011082F02LogY_exact q11EdgeS001G011082F02LogH0_exact q11EdgeS001G011082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082F02LogDown = N3.frac (103258829251) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G011082F02LogUp = N3.frac (826070634009) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G011082F02LogY = N3.frac (-34180124221) (240697782723) := rfl
  have hBridge7 : q11EdgeS001G011082F02LogH0 = N3.frac (84334527347886912931543611771357617450272445994097073129471503314863536404714389062161277424038305608523184252551076) (83764571477658411246083392785945033361887864295229671339211050920110007187765521676192743452879318321986165301129955) := rfl
  have hBridge8 : q11EdgeS001G011082F02LogP6 = N3.frac (2542632775757136218514404274413352858628162621290689448027217764517605069661172220514956463865319459146286927682841968417805041) (37815084530780049632697559721240203298293058001831965740389609835468922530186808628787542129305943542938707479461167343412584579195835121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (103258829251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103258829250 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G011082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (240697782723 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240697782722 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-34180124221 : Int) * 1 < (0 : Int) * 240697782723 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34180124220 rfl
  have hBridge16 : q11EdgeS001G011082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G011082F02LogY) = N3.frac (34180124221) (240697782723) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-34180124221) (240697782723))
  have hInt18 : (240697782723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (83764571477658411246083392785945033361887864295229671339211050920110007187765521676192743452879318321986165301129955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20161946625414627318923160161530063288360671389223700957388121964609127741338753800286987725490426950205778969463339774976767465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-34180124221 : Int) * (84334527347886912931543611771357617450272445994097073129471503314863536404714389062161277424038305608523184252551076 : Int) * (20161946625414627318923160161530063288360671389223700957388121964609127741338753800286987725490426950205778969463339774976767465 : Int) = (-2882564620870096365860371919624001214264909494371751792297857199381648949976493548170796153089672177161683434110666813827211796 : Int) * 240697782723 * 83764571477658411246083392785945033361887864295229671339211050920110007187765521676192743452879318321986165301129955 := rfl
  have hBridge22 : (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogH0) = N3.frac (-2882564620870096365860371919624001214264909494371751792297857199381648949976493548170796153089672177161683434110666813827211796) (20161946625414627318923160161530063288360671389223700957388121964609127741338753800286987725490426950205778969463339774976767465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20161946625414627318923160161530063288360671389223700957388121964609127741338753800286987725490426950205778969463339774976767465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20161946625414627318923160161530063288360671389223700957388121964609127741338753800286987725490426950205778969463339774976767465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2882564620870096365860371919624001214264909494371751792297857199381648949976493548170796153089672177161683434110666813827211796 : Int) * (20161946625414627318923160161530063288360671389223700957388121964609127741338753800286987725490426950205778969463339774976767465 : Int) = (-5765129241740192731720743839248002428529818988743503584595714398763297899952987096341592306179344354323366868221333627654423592 : Int) * 1 * 20161946625414627318923160161530063288360671389223700957388121964609127741338753800286987725490426950205778969463339774976767465 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogH0)) = N3.frac (-5765129241740192731720743839248002428529818988743503584595714398763297899952987096341592306179344354323366868221333627654423592) (20161946625414627318923160161530063288360671389223700957388121964609127741338753800286987725490426950205778969463339774976767465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (240697782723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (37815084530780049632697559721240203298293058001831965740389609835468922530186808628787542129305943542938707479461167343412584579195835121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9102007000041574792194193186155390901584890431704187025736278133544442493989823871932685378368890769690765833797799042340665408387139508020990414483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34180124221 : Int) * (2542632775757136218514404274413352858628162621290689448027217764517605069661172220514956463865319459146286927682841968417805041 : Int) * (9102007000041574792194193186155390901584890431704187025736278133544442493989823871932685378368890769690765833797799042340665408387139508020990414483 : Int) = (86907504123764953276040538177261772609016050044704744684304226580229667422438224877675616523323516927468621799107982170832735129539998061 : Int) * 240697782723 * 37815084530780049632697559721240203298293058001831965740389609835468922530186808628787542129305943542938707479461167343412584579195835121 := rfl
  have hBridge32 : ((-q11EdgeS001G011082F02LogY) * q11EdgeS001G011082F02LogP6) = N3.frac (86907504123764953276040538177261772609016050044704744684304226580229667422438224877675616523323516927468621799107982170832735129539998061) (9102007000041574792194193186155390901584890431704187025736278133544442493989823871932685378368890769690765833797799042340665408387139508020990414483) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (240697782723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (240697782723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (57935422607768517294729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-34180124221 : Int) * (-34180124221 : Int) * (57935422607768517294729 : Int) = (1168280891762990856841 : Int) * 240697782723 * 240697782723 := rfl
  have hBridge37 : (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogY) = N3.frac (1168280891762990856841) (57935422607768517294729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G011082F02LogY ^ 2) = (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogY) := pow_two q11EdgeS001G011082F02LogY
  have hBridge39 : (q11EdgeS001G011082F02LogY ^ 2) = N3.frac (1168280891762990856841) (57935422607768517294729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (57935422607768517294729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (57935422607768517294729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 57935422607768517294729 - (1168280891762990856841 : Int) * 1) * (57935422607768517294729 : Int) = (56767141716005526437888 : Int) * 1 * 57935422607768517294729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G011082F02LogY ^ 2)) = N3.frac (56767141716005526437888) (57935422607768517294729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (9102007000041574792194193186155390901584890431704187025736278133544442493989823871932685378368890769690765833797799042340665408387139508020990414483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (57935422607768517294729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8918462971600921091052176778267017539453220088426828013697383794046263760756912281213392415868926095672077958653844875161499520175526121626272792576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (56767141716005526437888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (86907504123764953276040538177261772609016050044704744684304226580229667422438224877675616523323516927468621799107982170832735129539998061 : Int) * 57935422607768517294729 * (8918462971600921091052176778267017539453220088426828013697383794046263760756912281213392415868926095672077958653844875161499520175526121626272792576 : Int) = (86907504123764953276040538177261772609016050044704744684304226580229667422438224877675616523323516927468621799107982170832735129539998061 : Int) * 9102007000041574792194193186155390901584890431704187025736278133544442493989823871932685378368890769690765833797799042340665408387139508020990414483 * (56767141716005526437888 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G011082F02LogY) * q11EdgeS001G011082F02LogP6) / ((1 : Rat) - (q11EdgeS001G011082F02LogY ^ 2))) = N3.frac (86907504123764953276040538177261772609016050044704744684304226580229667422438224877675616523323516927468621799107982170832735129539998061) (8918462971600921091052176778267017539453220088426828013697383794046263760756912281213392415868926095672077958653844875161499520175526121626272792576) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8918462971600921091052176778267017539453220088426828013697383794046263760756912281213392415868926095672077958653844875161499520175526121626272792576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4459231485800460545526088389133508769726610044213414006848691897023131880378456140606696207934463047836038979326922437580749760087763060813136396288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (86907504123764953276040538177261772609016050044704744684304226580229667422438224877675616523323516927468621799107982170832735129539998061 : Int) * (4459231485800460545526088389133508769726610044213414006848691897023131880378456140606696207934463047836038979326922437580749760087763060813136396288 : Int) = (86907504123764953276040538177261772609016050044704744684304226580229667422438224877675616523323516927468621799107982170832735129539998061 : Int) * 1 * 8918462971600921091052176778267017539453220088426828013697383794046263760756912281213392415868926095672077958653844875161499520175526121626272792576 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G011082F02LogY) * q11EdgeS001G011082F02LogP6) / ((1 : Rat) - (q11EdgeS001G011082F02LogY ^ 2)))) = N3.frac (86907504123764953276040538177261772609016050044704744684304226580229667422438224877675616523323516927468621799107982170832735129539998061) (4459231485800460545526088389133508769726610044213414006848691897023131880378456140606696207934463047836038979326922437580749760087763060813136396288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G011082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G011082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G011082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G011082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((826070634009 : Int) * 137438953472 - (103258829251 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS001G011082F02LogUp - q11EdgeS001G011082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826070634008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (103258829251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (826070634008 : Int) = (1 : Int) * 1099511627776 * (103258829251 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G011082F02LogUp - q11EdgeS001G011082F02LogDown) / q11EdgeS001G011082F02LogDown) = N3.frac (1) (826070634008) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (20161946625414627318923160161530063288360671389223700957388121964609127741338753800286987725490426950205778969463339774976767465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4459231485800460545526088389133508769726610044213414006848691897023131880378456140606696207934463047836038979326922437580749760087763060813136396288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1716804122033177310027544029816400876344744867022164392636746380353905773945705614133578040054768273416875007040865138468588657633788778413057512570880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5765129241740192731720743839248002428529818988743503584595714398763297899952987096341592306179344354323366868221333627654423592 : Int) * 4459231485800460545526088389133508769726610044213414006848691897023131880378456140606696207934463047836038979326922437580749760087763060813136396288 - (86907504123764953276040538177261772609016050044704744684304226580229667422438224877675616523323516927468621799107982170832735129539998061 : Int) * 20161946625414627318923160161530063288360671389223700957388121964609127741338753800286987725490426950205778969463339774976767465) * (1716804122033177310027544029816400876344744867022164392636746380353905773945705614133578040054768273416875007040865138468588657633788778413057512570880 : Int) = (-490904863048888894912772612668811027900925520666290609214555458380329588126446663255739686494834263495104858702688831062915527639801885669537344034029 : Int) * 20161946625414627318923160161530063288360671389223700957388121964609127741338753800286987725490426950205778969463339774976767465 * 4459231485800460545526088389133508769726610044213414006848691897023131880378456140606696207934463047836038979326922437580749760087763060813136396288 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082F02LogY) * q11EdgeS001G011082F02LogP6) / ((1 : Rat) - (q11EdgeS001G011082F02LogY ^ 2))))) = N3.frac (-490904863048888894912772612668811027900925520666290609214555458380329588126446663255739686494834263495104858702688831062915527639801885669537344034029) (1716804122033177310027544029816400876344744867022164392636746380353905773945705614133578040054768273416875007040865138468588657633788778413057512570880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G011082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1716804122033177310027544029816400876344744867022164392636746380353905773945705614133578040054768273416875007040865138468588657633788778413057512570880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (32745439949668451500464325519874589468855759945338523724303176505163302878297912867232857514472356289231777325455954331752560761142516678105497600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-490904863048888894912772612668811027900925520666290609214555458380329588126446663255739686494834263495104858702688831062915527639801885669537344034029 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1716804122033177310027544029816400876344744867022164392636746380353905773945705614133578040054768273416875007040865138468588657633788778413057512570880) * (32745439949668451500464325519874589468855759945338523724303176505163302878297912867232857514472356289231777325455954331752560761142516678105497600000000000000000000 : Int) = (104123779692765365145041641241293798272689740244750809186583593985888872146827366395206528810438459928621153286644456951517097913174458768157649785235992548743988871 : Int) * 1716804122033177310027544029816400876344744867022164392636746380353905773945705614133578040054768273416875007040865138468588657633788778413057512570880 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082F02LogY) * q11EdgeS001G011082F02LogP6) / ((1 : Rat) - (q11EdgeS001G011082F02LogY ^ 2))))) + ((q11EdgeS001G011082F02LogK : Rat) * L2.lo)) = N3.frac (104123779692765365145041641241293798272689740244750809186583593985888872146827366395206528810438459928621153286644456951517097913174458768157649785235992548743988871) (32745439949668451500464325519874589468855759945338523724303176505163302878297912867232857514472356289231777325455954331752560761142516678105497600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (20161946625414627318923160161530063288360671389223700957388121964609127741338753800286987725490426950205778969463339774976767465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4459231485800460545526088389133508769726610044213414006848691897023131880378456140606696207934463047836038979326922437580749760087763060813136396288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1716804122033177310027544029816400876344744867022164392636746380353905773945705614133578040054768273416875007040865138468588657633788778413057512570880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5765129241740192731720743839248002428529818988743503584595714398763297899952987096341592306179344354323366868221333627654423592 : Int) * 4459231485800460545526088389133508769726610044213414006848691897023131880378456140606696207934463047836038979326922437580749760087763060813136396288 + (86907504123764953276040538177261772609016050044704744684304226580229667422438224877675616523323516927468621799107982170832735129539998061 : Int) * 20161946625414627318923160161530063288360671389223700957388121964609127741338753800286987725490426950205778969463339774976767465) * (1716804122033177310027544029816400876344744867022164392636746380353905773945705614133578040054768273416875007040865138468588657633788778413057512570880 : Int) = (-490904862981970116737473598646259813504433955757348250680132804973415333659669819340462253339024038772145750668537992277602381368260679619791545527059 : Int) * 20161946625414627318923160161530063288360671389223700957388121964609127741338753800286987725490426950205778969463339774976767465 * 4459231485800460545526088389133508769726610044213414006848691897023131880378456140606696207934463047836038979326922437580749760087763060813136396288 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082F02LogY) * q11EdgeS001G011082F02LogP6) / ((1 : Rat) - (q11EdgeS001G011082F02LogY ^ 2))))) = N3.frac (-490904862981970116737473598646259813504433955757348250680132804973415333659669819340462253339024038772145750668537992277602381368260679619791545527059) (1716804122033177310027544029816400876344744867022164392636746380353905773945705614133578040054768273416875007040865138468588657633788778413057512570880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1716804122033177310027544029816400876344744867022164392636746380353905773945705614133578040054768273416875007040865138468588657633788778413057512570880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826070634008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1716804122033177310027544029816400876344744867022164392636746380353905773945705614133578040054768273416875007040865138468588657633788778413057512570880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-490904862981970116737473598646259813504433955757348250680132804973415333659669819340462253339024038772145750668537992277602381368260679619791545527059 : Int) * 826070634008 + (1 : Int) * 1716804122033177310027544029816400876344744867022164392636746380353905773945705614133578040054768273416875007040865138468588657633788778413057512570880) * (1716804122033177310027544029816400876344744867022164392636746380353905773945705614133578040054768273416875007040865138468588657633788778413057512570880 : Int) = (-490904862979891839104357117363664538268496154977884587454469156594853752697665287986730982263112958907457715245044932090145190320153610449664221735699 : Int) * 1716804122033177310027544029816400876344744867022164392636746380353905773945705614133578040054768273416875007040865138468588657633788778413057512570880 * 826070634008 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082F02LogY) * q11EdgeS001G011082F02LogP6) / ((1 : Rat) - (q11EdgeS001G011082F02LogY ^ 2))))) + ((q11EdgeS001G011082F02LogUp - q11EdgeS001G011082F02LogDown) / q11EdgeS001G011082F02LogDown)) = N3.frac (-490904862979891839104357117363664538268496154977884587454469156594853752697665287986730982263112958907457715245044932090145190320153610449664221735699) (1716804122033177310027544029816400876344744867022164392636746380353905773945705614133578040054768273416875007040865138468588657633788778413057512570880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G011082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1716804122033177310027544029816400876344744867022164392636746380353905773945705614133578040054768273416875007040865138468588657633788778413057512570880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (32745439949668451500464325519874589468855759945338523724303176505163302878297912867232857514472356289231777325455954331752560761142516678105497600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-490904862979891839104357117363664538268496154977884587454469156594853752697665287986730982263112958907457715245044932090145190320153610449664221735699 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1716804122033177310027544029816400876344744867022164392636746380353905773945705614133578040054768273416875007040865138468588657633788778413057512570880) * (32745439949668451500464325519874589468855759945338523724303176505163302878297912867232857514472356289231777325455954331752560761142516678105497600000000000000000000 : Int) = (104123779694081379545848059010064252225146540435437760368792800111540930889197306336055417839015307627945094205717900180045210560323594375156399815496058464654047609 : Int) * 1716804122033177310027544029816400876344744867022164392636746380353905773945705614133578040054768273416875007040865138468588657633788778413057512570880 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082F02LogY) * q11EdgeS001G011082F02LogP6) / ((1 : Rat) - (q11EdgeS001G011082F02LogY ^ 2))))) + ((q11EdgeS001G011082F02LogUp - q11EdgeS001G011082F02LogDown) / q11EdgeS001G011082F02LogDown)) + ((q11EdgeS001G011082F02LogK : Rat) * L2.hi)) = N3.frac (104123779694081379545848059010064252225146540435437760368792800111540930889197306336055417839015307627945094205717900180045210560323594375156399815496058464654047609) (32745439949668451500464325519874589468855759945338523724303176505163302878297912867232857514472356289231777325455954331752560761142516678105497600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (32745439949668451500464325519874589468855759945338523724303176505163302878297912867232857514472356289231777325455954331752560761142516678105497600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3496221357115 : Int) * 32745439949668451500464325519874589468855759945338523724303176505163302878297912867232857514472356289231777325455954331752560761142516678105497600000000000000000000 ≤ (104123779692765365145041641241293798272689740244750809186583593985888872146827366395206528810438459928621153286644456951517097913174458768157649785235992548743988871 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24489002205807074778492229652501360044467214759826055133532194544390693307809902099864757703063039835757493812722118511834857392288885736987555572510227848438480896 rfl
  have hInt115 : (104123779692765365145041641241293798272689740244750809186583593985888872146827366395206528810438459928621153286644456951517097913174458768157649785235992548743988871 : Int) * 1099511627776 < ((3496221357115 : Int)+1) * 32745439949668451500464325519874589468855759945338523724303176505163302878297912867232857514472356289231777325455954331752560761142516678105497600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8256437743861376721972095867373229424388545185512468590770981960772609570488010767368099811409316453474283512733835819917703368853630941117942027489772151561519103 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082F02LogY) * q11EdgeS001G011082F02LogP6) / ((1 : Rat) - (q11EdgeS001G011082F02LogY ^ 2))))) + ((q11EdgeS001G011082F02LogK : Rat) * L2.lo))) = N3.frac (3496221357115) 1099511627776 := root129_rdn_cert (3496221357115 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (32745439949668451500464325519874589468855759945338523724303176505163302878297912867232857514472356289231777325455954331752560761142516678105497600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3496221357160 : Int)-1) * 32745439949668451500464325519874589468855759945338523724303176505163302878297912867232857514472356289231777325455954331752560761142516678105497600000000000000000000 < (104123779694081379545848059010064252225146540435437760368792800111540930889197306336055417839015307627945094205717900180045210560323594375156399815496058464654047609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30662780427716896766353710138248715397410667158422810252597925545949450996820866993336221656786257767254341384730025158760600984575615668919992983835247278590787583 rfl
  have hInt119 : (104123779694081379545848059010064252225146540435437760368792800111540930889197306336055417839015307627945094205717900180045210560323594375156399815496058464654047609 : Int) * 1099511627776 ≤ (3496221357160 : Int) * 32745439949668451500464325519874589468855759945338523724303176505163302878297912867232857514472356289231777325455954331752560761142516678105497600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2082659521951554734110615381625874071445092786915713471705250959213851881477045873896635857686098521977435940725929172991959776566901009185504616164752721409212416 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082F02LogY) * q11EdgeS001G011082F02LogP6) / ((1 : Rat) - (q11EdgeS001G011082F02LogY ^ 2))))) + ((q11EdgeS001G011082F02LogUp - q11EdgeS001G011082F02LogDown) / q11EdgeS001G011082F02LogDown)) + ((q11EdgeS001G011082F02LogK : Rat) * L2.hi))) = N3.frac (3496221357160) 1099511627776 := root129_rup_cert (3496221357160 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G011082F02LogPositive.lo = N3.frac (3496221357115) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G011082F02LogPositive.hi = N3.frac (437027669645) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3496221357115 : Int) * 1099511627776 = (3496221357115 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082F02LogY) * q11EdgeS001G011082F02LogP6) / ((1 : Rat) - (q11EdgeS001G011082F02LogY ^ 2))))) + ((q11EdgeS001G011082F02LogK : Rat) * L2.lo))) = q11EdgeS001G011082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3496221357160 : Int) * 137438953472 = (437027669645 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G011082F02LogY * q11EdgeS001G011082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082F02LogY) * q11EdgeS001G011082F02LogP6) / ((1 : Rat) - (q11EdgeS001G011082F02LogY ^ 2))))) + ((q11EdgeS001G011082F02LogUp - q11EdgeS001G011082F02LogDown) / q11EdgeS001G011082F02LogDown)) + ((q11EdgeS001G011082F02LogK : Rat) * L2.hi))) = q11EdgeS001G011082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G011082F02LogValue : QI := ⟨((3496221357115 : Rat) / 1099511627776), ((437027669645 : Rat) / 137438953472)⟩
theorem q11EdgeS001G011082F02LogValue_exact : logI q11EdgeS001G011082F02LogArgument = q11EdgeS001G011082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G011082F02LogArgument q11EdgeS001G011082F02LogK q11EdgeS001G011082F02LogPositive q11EdgeS001G011082F02LogValue q11EdgeS001G011082F02LogK_exact q11EdgeS001G011082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082F02LogArgument = N3.frac (602924473703494576653191151166364001909586841) (25078154723405459334410359353144696025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25078154723405459334410359353144696025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25078154723405459334410359353144696024999999 rfl
  have hInt7 : (0 : Int) * 25078154723405459334410359353144696025000000 < (602924473703494576653191151166364001909586841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602924473703494576653191151166364001909586840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G011082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G011082F02LogPositive.lo = N3.frac (3496221357115) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G011082F02LogPositive.hi = N3.frac (437027669645) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G011082F02LogValue.lo = N3.frac (3496221357115) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G011082F02LogValue.hi = N3.frac (437027669645) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3496221357115 : Int) * 1099511627776 = (3496221357115 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G011082F02LogPositive.lo = q11EdgeS001G011082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (437027669645 : Int) * 137438953472 = (437027669645 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G011082F02LogPositive.hi = q11EdgeS001G011082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G011082F02AtanMagnitude : Rat := ((24550350466340876217029 : Rat) / 452510423450000000000)
def q11EdgeS001G011082F02AtanReduced : Rat := ((452510423450000000000 : Rat) / 24550350466340876217029)
def q11EdgeS001G011082F02AtanRatio : Rat := ((452510423450000000000 : Rat) / 24550350466340876217029)
def q11EdgeS001G011082F02AtanDown : Rat := ((20266125037 : Rat) / 1099511627776)
def q11EdgeS001G011082F02AtanUp : Rat := ((10133062519 : Rat) / 549755813888)
def q11EdgeS001G011082F02AtanIndex : Nat := 0
theorem q11EdgeS001G011082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G011082F02AtanArgument = q11EdgeS001G011082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G011082F02AtanArgument = N3.frac (24550350466340876217029) (452510423450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt5 : (0 : Int) * 452510423450000000000 ≤ (24550350466340876217029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24550350466340876217029 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G011082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G011082F02AtanMagnitude = N3.frac (24550350466340876217029) (452510423450000000000) := rfl
  have hInt8 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24550350466340876217029 : Int) * 452510423450000000000 = (24550350466340876217029 : Int) * 452510423450000000000 := rfl
  have hBridge11 : q11EdgeS001G011082F02AtanArgument = q11EdgeS001G011082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G011082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G011082F02AtanMagnitude = q11EdgeS001G011082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G011082F02AtanMagnitude = N3.frac (24550350466340876217029) (452510423450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt5 : (1 : Int) * 452510423450000000000 < (24550350466340876217029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24097840042890876217028 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G011082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24550350466340876217029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24550350466340876217029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 452510423450000000000 * (24550350466340876217029 : Int) = (452510423450000000000 : Int) * 1 * (24550350466340876217029 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G011082F02AtanMagnitude) = N3.frac (452510423450000000000) (24550350466340876217029) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G011082F02AtanReduced = N3.frac (452510423450000000000) (24550350466340876217029) := rfl
  have hInt14 : (24550350466340876217029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24550350466340876217029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (452510423450000000000 : Int) * 24550350466340876217029 = (452510423450000000000 : Int) * 24550350466340876217029 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G011082F02AtanMagnitude) = q11EdgeS001G011082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G011082F02AtanIndex_exact : atIdx q11EdgeS001G011082F02AtanReduced = q11EdgeS001G011082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G011082F02AtanReduced = N3.frac (452510423450000000000) (24550350466340876217029) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24550350466340876217029 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24550350466340876217028 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (452510423450000000000 : Int) * 8 < (1 : Int) * 24550350466340876217029 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20930267078740876217028 rfl
  have hBridge13 : q11EdgeS001G011082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G011082F02AtanIndex]
theorem q11EdgeS001G011082F02AtanRatio_exact : (q11EdgeS001G011082F02AtanReduced - (q11EdgeS001G011082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G011082F02AtanReduced * ((q11EdgeS001G011082F02AtanIndex : Rat) / 4)) = q11EdgeS001G011082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G011082F02AtanReduced = N3.frac (452510423450000000000) (24550350466340876217029) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G011082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G011082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G011082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G011082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24550350466340876217029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24550350466340876217029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((452510423450000000000 : Int) * 1 - (0 : Int) * 24550350466340876217029) * (24550350466340876217029 : Int) = (452510423450000000000 : Int) * 24550350466340876217029 * 1 := rfl
  have hBridge16 : (q11EdgeS001G011082F02AtanReduced - ((q11EdgeS001G011082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (452510423450000000000) (24550350466340876217029) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24550350466340876217029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (452510423450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24550350466340876217029 * 1 := rfl
  have hBridge22 : (q11EdgeS001G011082F02AtanReduced * ((q11EdgeS001G011082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G011082F02AtanReduced * ((q11EdgeS001G011082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24550350466340876217029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24550350466340876217029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (452510423450000000000 : Int) * 1 * (24550350466340876217029 : Int) = (452510423450000000000 : Int) * 24550350466340876217029 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G011082F02AtanReduced - ((q11EdgeS001G011082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G011082F02AtanReduced * ((q11EdgeS001G011082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (452510423450000000000) (24550350466340876217029) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G011082F02AtanRatio = N3.frac (452510423450000000000) (24550350466340876217029) := rfl
  have hInt35 : (24550350466340876217029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24550350466340876217029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (452510423450000000000 : Int) * 24550350466340876217029 = (452510423450000000000 : Int) * 24550350466340876217029 := rfl
  have hBridge38 : ((q11EdgeS001G011082F02AtanReduced - ((q11EdgeS001G011082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G011082F02AtanReduced * ((q11EdgeS001G011082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G011082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G011082F02AtanDown_exact : rdn q11EdgeS001G011082F02AtanRatio = q11EdgeS001G011082F02AtanDown := by
  have hBridge1 : q11EdgeS001G011082F02AtanRatio = N3.frac (452510423450000000000) (24550350466340876217029) := rfl
  have hInt2 : 0 < (24550350466340876217029 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (20266125037 : Int) * 24550350466340876217029 ≤ (452510423450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20081084468750737344927 rfl
  have hInt4 : (452510423450000000000 : Int) * 1099511627776 < ((20266125037 : Int)+1) * 24550350466340876217029 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4469265997590138872101 rfl
  have hBridge5 : (rdn q11EdgeS001G011082F02AtanRatio) = N3.frac (20266125037) 1099511627776 := root129_rdn_cert (20266125037 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G011082F02AtanDown = N3.frac (20266125037) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20266125037 : Int) * 1099511627776 = (20266125037 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G011082F02AtanRatio) = q11EdgeS001G011082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G011082F02AtanUp_exact : rup q11EdgeS001G011082F02AtanRatio = q11EdgeS001G011082F02AtanUp := by
  have hBridge1 : q11EdgeS001G011082F02AtanRatio = N3.frac (452510423450000000000) (24550350466340876217029) := rfl
  have hInt2 : 0 < (24550350466340876217029 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((20266125038 : Int)-1) * 24550350466340876217029 < (452510423450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20081084468750737344926 rfl
  have hInt4 : (452510423450000000000 : Int) * 1099511627776 ≤ (20266125038 : Int) * 24550350466340876217029 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4469265997590138872102 rfl
  have hBridge5 : (rup q11EdgeS001G011082F02AtanRatio) = N3.frac (20266125038) 1099511627776 := root129_rup_cert (20266125038 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G011082F02AtanUp = N3.frac (10133062519) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20266125038 : Int) * 549755813888 = (10133062519 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G011082F02AtanRatio) = q11EdgeS001G011082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G011082F02AtanH0 : Rat := ((8946482771420956089265917773502375257337665415915388623531441018761450101647578795260453432274022471810048462530548460757613 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G011082F02AtanH1 : Rat := ((2466562257762901463373997471892259925763999996850645314973250844626055130583112512291692478460291483 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G011082F02AtanH2 : Rat := ((1224127964767508671349530618769505417559107919422789500452983573512229594013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G011082F02AtanH3 : Rat := ((144650440300829554922980552037089699122188429196079 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G011082F02AtanH4 : Rat := ((13294487573344783057505615 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G011082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G011082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G011082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G011082F02AtanP1 : Rat := ((410715824015318251369 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G011082F02AtanP2 : Rat := ((168687488096581872466750574937003870374161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G011082F02AtanP3 : Rat := ((69282620674661812679113011459859678113423020049781290280476409 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G011082F02AtanP4 : Rat := ((28455468640334450914833094106541555066230009343123285171482736132985510146136453921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G011082F02AtanP5 : Rat := ((11687111250357011664528567839781763925472068868637245529081694326447560202259765145454764029336163667849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G011082F02AtanP6 : Rat := ((4800081527549076447884898907524780853875081732279691387485368816093279474689670975736908827367343557059414987842236005535281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G011082F02AtanH6_exact : hsum (-q11EdgeS001G011082F02AtanDown ^ 2) 6 0 = q11EdgeS001G011082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G011082F02AtanDown = N3.frac (20266125037) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20266125037 : Int) * (20266125037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (410715824015318251369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanDown) = N3.frac (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F02AtanDown ^ 2) = (q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanDown) := pow_two q11EdgeS001G011082F02AtanDown
  have hBridge8 : (q11EdgeS001G011082F02AtanDown ^ 2) = N3.frac (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082F02AtanDown ^ 2)) = N3.frac (-410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G011082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G011082F02AtanH5_exact : hsum (-q11EdgeS001G011082F02AtanDown ^ 2) 5 1 = q11EdgeS001G011082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G011082F02AtanDown = N3.frac (20266125037) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20266125037 : Int) * (20266125037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (410715824015318251369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanDown) = N3.frac (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F02AtanDown ^ 2) = (q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanDown) := pow_two q11EdgeS001G011082F02AtanDown
  have hBridge8 : (q11EdgeS001G011082F02AtanDown ^ 2) = N3.frac (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082F02AtanDown ^ 2)) = N3.frac (-410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-410715824015318251369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G011082F02AtanDown ^ 2)) * q11EdgeS001G011082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G011082F02AtanDown ^ 2)) * q11EdgeS001G011082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G011082F02AtanDown ^ 2)) * q11EdgeS001G011082F02AtanH6)) = q11EdgeS001G011082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082F02AtanDown ^ 2) 5 0 q11EdgeS001G011082F02AtanH6 q11EdgeS001G011082F02AtanH5 q11EdgeS001G011082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e10affc40f5fd2e4 : q11EdgeS001G011082F02AtanH4 = N3.frac (13294487573344783057505615) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G011082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F02AtanH4_exact : hsum (-q11EdgeS001G011082F02AtanDown ^ 2) 4 2 = q11EdgeS001G011082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G011082F02AtanDown = N3.frac (20266125037) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20266125037 : Int) * (20266125037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (410715824015318251369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanDown) = N3.frac (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F02AtanDown ^ 2) = (q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanDown) := pow_two q11EdgeS001G011082F02AtanDown
  have hBridge8 : (q11EdgeS001G011082F02AtanDown ^ 2) = N3.frac (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082F02AtanDown ^ 2)) = N3.frac (-410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082F02AtanH4 = N3.frac (13294487573344783057505615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e10affc40f5fd2e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-410715824015318251369 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-410715824015318251369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G011082F02AtanDown ^ 2)) * q11EdgeS001G011082F02AtanH5) = N3.frac (-410715824015318251369) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-410715824015318251369 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294487573344783057505615 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G011082F02AtanDown ^ 2)) * q11EdgeS001G011082F02AtanH5)) = N3.frac (13294487573344783057505615) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294487573344783057505615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294487573344783057505615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G011082F02AtanDown ^ 2)) * q11EdgeS001G011082F02AtanH5)) = q11EdgeS001G011082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082F02AtanDown ^ 2) 4 1 q11EdgeS001G011082F02AtanH5 q11EdgeS001G011082F02AtanH4 q11EdgeS001G011082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_78616ca80e9f3547 : q11EdgeS001G011082F02AtanH3 = N3.frac (144650440300829554922980552037089699122188429196079) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G011082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F02AtanH3_exact : hsum (-q11EdgeS001G011082F02AtanDown ^ 2) 3 3 = q11EdgeS001G011082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G011082F02AtanDown = N3.frac (20266125037) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20266125037 : Int) * (20266125037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (410715824015318251369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanDown) = N3.frac (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F02AtanDown ^ 2) = (q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanDown) := pow_two q11EdgeS001G011082F02AtanDown
  have hBridge8 : (q11EdgeS001G011082F02AtanDown ^ 2) = N3.frac (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082F02AtanDown ^ 2)) = N3.frac (-410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082F02AtanH3 = N3.frac (144650440300829554922980552037089699122188429196079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_78616ca80e9f3547
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082F02AtanH4 = N3.frac (13294487573344783057505615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e10affc40f5fd2e4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-410715824015318251369 : Int) * (13294487573344783057505615 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-5460256418547711312035200260331403392698936935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082F02AtanDown ^ 2)) * q11EdgeS001G011082F02AtanH4) = N3.frac (-5460256418547711312035200260331403392698936935) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-5460256418547711312035200260331403392698936935 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144650440300829554922980552037089699122188429196079 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G011082F02AtanDown ^ 2)) * q11EdgeS001G011082F02AtanH4)) = N3.frac (144650440300829554922980552037089699122188429196079) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144650440300829554922980552037089699122188429196079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144650440300829554922980552037089699122188429196079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G011082F02AtanDown ^ 2)) * q11EdgeS001G011082F02AtanH4)) = q11EdgeS001G011082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082F02AtanDown ^ 2) 3 2 q11EdgeS001G011082F02AtanH4 q11EdgeS001G011082F02AtanH3 q11EdgeS001G011082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d70fd91a2c6af9ca : q11EdgeS001G011082F02AtanH2 = N3.frac (1224127964767508671349530618769505417559107919422789500452983573512229594013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G011082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F02AtanH2_exact : hsum (-q11EdgeS001G011082F02AtanDown ^ 2) 2 4 = q11EdgeS001G011082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G011082F02AtanDown = N3.frac (20266125037) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20266125037 : Int) * (20266125037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (410715824015318251369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanDown) = N3.frac (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F02AtanDown ^ 2) = (q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanDown) := pow_two q11EdgeS001G011082F02AtanDown
  have hBridge8 : (q11EdgeS001G011082F02AtanDown ^ 2) = N3.frac (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082F02AtanDown ^ 2)) = N3.frac (-410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082F02AtanH2 = N3.frac (1224127964767508671349530618769505417559107919422789500452983573512229594013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d70fd91a2c6af9ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082F02AtanH3 = N3.frac (144650440300829554922980552037089699122188429196079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_78616ca80e9f3547
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-410715824015318251369 : Int) * (144650440300829554922980552037089699122188429196079 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-59410224782333810338909849067422781867684222402887505057904796711182151 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082F02AtanDown ^ 2)) * q11EdgeS001G011082F02AtanH3) = N3.frac (-59410224782333810338909849067422781867684222402887505057904796711182151) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-59410224782333810338909849067422781867684222402887505057904796711182151 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224127964767508671349530618769505417559107919422789500452983573512229594013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G011082F02AtanDown ^ 2)) * q11EdgeS001G011082F02AtanH3)) = N3.frac (1224127964767508671349530618769505417559107919422789500452983573512229594013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224127964767508671349530618769505417559107919422789500452983573512229594013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224127964767508671349530618769505417559107919422789500452983573512229594013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G011082F02AtanDown ^ 2)) * q11EdgeS001G011082F02AtanH3)) = q11EdgeS001G011082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082F02AtanDown ^ 2) 2 3 q11EdgeS001G011082F02AtanH3 q11EdgeS001G011082F02AtanH2 q11EdgeS001G011082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4e399af76f890d0a : q11EdgeS001G011082F02AtanH1 = N3.frac (2466562257762901463373997471892259925763999996850645314973250844626055130583112512291692478460291483) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G011082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F02AtanH1_exact : hsum (-q11EdgeS001G011082F02AtanDown ^ 2) 1 5 = q11EdgeS001G011082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G011082F02AtanDown = N3.frac (20266125037) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20266125037 : Int) * (20266125037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (410715824015318251369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanDown) = N3.frac (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F02AtanDown ^ 2) = (q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanDown) := pow_two q11EdgeS001G011082F02AtanDown
  have hBridge8 : (q11EdgeS001G011082F02AtanDown ^ 2) = N3.frac (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082F02AtanDown ^ 2)) = N3.frac (-410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082F02AtanH1 = N3.frac (2466562257762901463373997471892259925763999996850645314973250844626055130583112512291692478460291483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4e399af76f890d0a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082F02AtanH2 = N3.frac (1224127964767508671349530618769505417559107919422789500452983573512229594013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d70fd91a2c6af9ca
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-410715824015318251369 : Int) * (1224127964767508671349530618769505417559107919422789500452983573512229594013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-502768725749681792252598733572766602123726471288634315582212408608652693527322984828731951453797 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082F02AtanDown ^ 2)) * q11EdgeS001G011082F02AtanH2) = N3.frac (-502768725749681792252598733572766602123726471288634315582212408608652693527322984828731951453797) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-502768725749681792252598733572766602123726471288634315582212408608652693527322984828731951453797 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466562257762901463373997471892259925763999996850645314973250844626055130583112512291692478460291483 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G011082F02AtanDown ^ 2)) * q11EdgeS001G011082F02AtanH2)) = N3.frac (2466562257762901463373997471892259925763999996850645314973250844626055130583112512291692478460291483) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466562257762901463373997471892259925763999996850645314973250844626055130583112512291692478460291483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466562257762901463373997471892259925763999996850645314973250844626055130583112512291692478460291483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G011082F02AtanDown ^ 2)) * q11EdgeS001G011082F02AtanH2)) = q11EdgeS001G011082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082F02AtanDown ^ 2) 1 4 q11EdgeS001G011082F02AtanH2 q11EdgeS001G011082F02AtanH1 q11EdgeS001G011082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8b482221f91d2097 : q11EdgeS001G011082F02AtanH0 = N3.frac (8946482771420956089265917773502375257337665415915388623531441018761450101647578795260453432274022471810048462530548460757613) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G011082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F02AtanH0_exact : hsum (-q11EdgeS001G011082F02AtanDown ^ 2) 0 6 = q11EdgeS001G011082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G011082F02AtanDown = N3.frac (20266125037) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20266125037 : Int) * (20266125037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (410715824015318251369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanDown) = N3.frac (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F02AtanDown ^ 2) = (q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanDown) := pow_two q11EdgeS001G011082F02AtanDown
  have hBridge8 : (q11EdgeS001G011082F02AtanDown ^ 2) = N3.frac (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082F02AtanDown ^ 2)) = N3.frac (-410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082F02AtanH0 = N3.frac (8946482771420956089265917773502375257337665415915388623531441018761450101647578795260453432274022471810048462530548460757613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8b482221f91d2097
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082F02AtanH1 = N3.frac (2466562257762901463373997471892259925763999996850645314973250844626055130583112512291692478460291483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4e399af76f890d0a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-410715824015318251369 : Int) * (2466562257762901463373997471892259925763999996850645314973250844626055130583112512291692478460291483 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1013056150182173891842157488060887214765156237870848426793651651893908640775944131267716841655114115356028355021603790227 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082F02AtanDown ^ 2)) * q11EdgeS001G011082F02AtanH1) = N3.frac (-1013056150182173891842157488060887214765156237870848426793651651893908640775944131267716841655114115356028355021603790227) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1013056150182173891842157488060887214765156237870848426793651651893908640775944131267716841655114115356028355021603790227 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946482771420956089265917773502375257337665415915388623531441018761450101647578795260453432274022471810048462530548460757613 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G011082F02AtanDown ^ 2)) * q11EdgeS001G011082F02AtanH1)) = N3.frac (8946482771420956089265917773502375257337665415915388623531441018761450101647578795260453432274022471810048462530548460757613) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946482771420956089265917773502375257337665415915388623531441018761450101647578795260453432274022471810048462530548460757613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946482771420956089265917773502375257337665415915388623531441018761450101647578795260453432274022471810048462530548460757613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G011082F02AtanDown ^ 2)) * q11EdgeS001G011082F02AtanH1)) = q11EdgeS001G011082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082F02AtanDown ^ 2) 0 5 q11EdgeS001G011082F02AtanH1 q11EdgeS001G011082F02AtanH0 q11EdgeS001G011082F02AtanH1_exact hBridge33
theorem q11EdgeS001G011082F02AtanP0_exact : (q11EdgeS001G011082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G011082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G011082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G011082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4bc3980b7e9c188d : q11EdgeS001G011082F02AtanP1 = N3.frac (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G011082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F02AtanP1_exact : (q11EdgeS001G011082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G011082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G011082F02AtanP1 = N3.frac (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4bc3980b7e9c188d
  have hBridge2 : q11EdgeS001G011082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G011082F02AtanDown = N3.frac (20266125037) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20266125037 : Int) * (20266125037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (410715824015318251369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanDown) = N3.frac (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F02AtanDown ^ 2) = (q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanDown) := pow_two q11EdgeS001G011082F02AtanDown
  have hBridge10 : (q11EdgeS001G011082F02AtanDown ^ 2) = N3.frac (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (410715824015318251369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (410715824015318251369 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082F02AtanP0 * (q11EdgeS001G011082F02AtanDown ^ 2)) = N3.frac (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (410715824015318251369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (410715824015318251369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082F02AtanP0 * (q11EdgeS001G011082F02AtanDown ^ 2)) = q11EdgeS001G011082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F02AtanDown ^ 2) 0 q11EdgeS001G011082F02AtanP0 q11EdgeS001G011082F02AtanP1 q11EdgeS001G011082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_eee97e0210b3609f : q11EdgeS001G011082F02AtanP2 = N3.frac (168687488096581872466750574937003870374161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G011082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F02AtanP2_exact : (q11EdgeS001G011082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G011082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G011082F02AtanP2 = N3.frac (168687488096581872466750574937003870374161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eee97e0210b3609f
  have hBridge2 : q11EdgeS001G011082F02AtanP1 = N3.frac (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4bc3980b7e9c188d
  have hBridge3 : q11EdgeS001G011082F02AtanDown = N3.frac (20266125037) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20266125037 : Int) * (20266125037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (410715824015318251369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanDown) = N3.frac (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F02AtanDown ^ 2) = (q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanDown) := pow_two q11EdgeS001G011082F02AtanDown
  have hBridge10 : (q11EdgeS001G011082F02AtanDown ^ 2) = N3.frac (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (410715824015318251369 : Int) * (410715824015318251369 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (168687488096581872466750574937003870374161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082F02AtanP1 * (q11EdgeS001G011082F02AtanDown ^ 2)) = N3.frac (168687488096581872466750574937003870374161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (168687488096581872466750574937003870374161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (168687488096581872466750574937003870374161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082F02AtanP1 * (q11EdgeS001G011082F02AtanDown ^ 2)) = q11EdgeS001G011082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F02AtanDown ^ 2) 1 q11EdgeS001G011082F02AtanP1 q11EdgeS001G011082F02AtanP2 q11EdgeS001G011082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_32ca6090bfb402f5 : q11EdgeS001G011082F02AtanP3 = N3.frac (69282620674661812679113011459859678113423020049781290280476409) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G011082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F02AtanP3_exact : (q11EdgeS001G011082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G011082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G011082F02AtanP3 = N3.frac (69282620674661812679113011459859678113423020049781290280476409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_32ca6090bfb402f5
  have hBridge2 : q11EdgeS001G011082F02AtanP2 = N3.frac (168687488096581872466750574937003870374161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eee97e0210b3609f
  have hBridge3 : q11EdgeS001G011082F02AtanDown = N3.frac (20266125037) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20266125037 : Int) * (20266125037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (410715824015318251369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanDown) = N3.frac (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F02AtanDown ^ 2) = (q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanDown) := pow_two q11EdgeS001G011082F02AtanDown
  have hBridge10 : (q11EdgeS001G011082F02AtanDown ^ 2) = N3.frac (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (168687488096581872466750574937003870374161 : Int) * (410715824015318251369 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (69282620674661812679113011459859678113423020049781290280476409 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082F02AtanP2 * (q11EdgeS001G011082F02AtanDown ^ 2)) = N3.frac (69282620674661812679113011459859678113423020049781290280476409) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69282620674661812679113011459859678113423020049781290280476409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (69282620674661812679113011459859678113423020049781290280476409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082F02AtanP2 * (q11EdgeS001G011082F02AtanDown ^ 2)) = q11EdgeS001G011082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F02AtanDown ^ 2) 2 q11EdgeS001G011082F02AtanP2 q11EdgeS001G011082F02AtanP3 q11EdgeS001G011082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4263cdf9b28c22ea : q11EdgeS001G011082F02AtanP4 = N3.frac (28455468640334450914833094106541555066230009343123285171482736132985510146136453921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G011082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F02AtanP4_exact : (q11EdgeS001G011082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G011082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G011082F02AtanP4 = N3.frac (28455468640334450914833094106541555066230009343123285171482736132985510146136453921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4263cdf9b28c22ea
  have hBridge2 : q11EdgeS001G011082F02AtanP3 = N3.frac (69282620674661812679113011459859678113423020049781290280476409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_32ca6090bfb402f5
  have hBridge3 : q11EdgeS001G011082F02AtanDown = N3.frac (20266125037) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20266125037 : Int) * (20266125037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (410715824015318251369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanDown) = N3.frac (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F02AtanDown ^ 2) = (q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanDown) := pow_two q11EdgeS001G011082F02AtanDown
  have hBridge10 : (q11EdgeS001G011082F02AtanDown ^ 2) = N3.frac (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (69282620674661812679113011459859678113423020049781290280476409 : Int) * (410715824015318251369 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (28455468640334450914833094106541555066230009343123285171482736132985510146136453921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082F02AtanP3 * (q11EdgeS001G011082F02AtanDown ^ 2)) = N3.frac (28455468640334450914833094106541555066230009343123285171482736132985510146136453921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28455468640334450914833094106541555066230009343123285171482736132985510146136453921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (28455468640334450914833094106541555066230009343123285171482736132985510146136453921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082F02AtanP3 * (q11EdgeS001G011082F02AtanDown ^ 2)) = q11EdgeS001G011082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F02AtanDown ^ 2) 3 q11EdgeS001G011082F02AtanP3 q11EdgeS001G011082F02AtanP4 q11EdgeS001G011082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c105147cb205447d : q11EdgeS001G011082F02AtanP5 = N3.frac (11687111250357011664528567839781763925472068868637245529081694326447560202259765145454764029336163667849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G011082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F02AtanP5_exact : (q11EdgeS001G011082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G011082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G011082F02AtanP5 = N3.frac (11687111250357011664528567839781763925472068868637245529081694326447560202259765145454764029336163667849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c105147cb205447d
  have hBridge2 : q11EdgeS001G011082F02AtanP4 = N3.frac (28455468640334450914833094106541555066230009343123285171482736132985510146136453921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4263cdf9b28c22ea
  have hBridge3 : q11EdgeS001G011082F02AtanDown = N3.frac (20266125037) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20266125037 : Int) * (20266125037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (410715824015318251369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanDown) = N3.frac (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F02AtanDown ^ 2) = (q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanDown) := pow_two q11EdgeS001G011082F02AtanDown
  have hBridge10 : (q11EdgeS001G011082F02AtanDown ^ 2) = N3.frac (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28455468640334450914833094106541555066230009343123285171482736132985510146136453921 : Int) * (410715824015318251369 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (11687111250357011664528567839781763925472068868637245529081694326447560202259765145454764029336163667849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082F02AtanP4 * (q11EdgeS001G011082F02AtanDown ^ 2)) = N3.frac (11687111250357011664528567839781763925472068868637245529081694326447560202259765145454764029336163667849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11687111250357011664528567839781763925472068868637245529081694326447560202259765145454764029336163667849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (11687111250357011664528567839781763925472068868637245529081694326447560202259765145454764029336163667849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082F02AtanP4 * (q11EdgeS001G011082F02AtanDown ^ 2)) = q11EdgeS001G011082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F02AtanDown ^ 2) 4 q11EdgeS001G011082F02AtanP4 q11EdgeS001G011082F02AtanP5 q11EdgeS001G011082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9579fc3e2ef64fce : q11EdgeS001G011082F02AtanP6 = N3.frac (4800081527549076447884898907524780853875081732279691387485368816093279474689670975736908827367343557059414987842236005535281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G011082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F02AtanP6_exact : (q11EdgeS001G011082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G011082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G011082F02AtanP6 = N3.frac (4800081527549076447884898907524780853875081732279691387485368816093279474689670975736908827367343557059414987842236005535281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9579fc3e2ef64fce
  have hBridge2 : q11EdgeS001G011082F02AtanP5 = N3.frac (11687111250357011664528567839781763925472068868637245529081694326447560202259765145454764029336163667849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c105147cb205447d
  have hBridge3 : q11EdgeS001G011082F02AtanDown = N3.frac (20266125037) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20266125037 : Int) * (20266125037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (410715824015318251369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanDown) = N3.frac (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F02AtanDown ^ 2) = (q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanDown) := pow_two q11EdgeS001G011082F02AtanDown
  have hBridge10 : (q11EdgeS001G011082F02AtanDown ^ 2) = N3.frac (410715824015318251369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11687111250357011664528567839781763925472068868637245529081694326447560202259765145454764029336163667849 : Int) * (410715824015318251369 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4800081527549076447884898907524780853875081732279691387485368816093279474689670975736908827367343557059414987842236005535281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082F02AtanP5 * (q11EdgeS001G011082F02AtanDown ^ 2)) = N3.frac (4800081527549076447884898907524780853875081732279691387485368816093279474689670975736908827367343557059414987842236005535281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4800081527549076447884898907524780853875081732279691387485368816093279474689670975736908827367343557059414987842236005535281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4800081527549076447884898907524780853875081732279691387485368816093279474689670975736908827367343557059414987842236005535281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082F02AtanP5 * (q11EdgeS001G011082F02AtanDown ^ 2)) = q11EdgeS001G011082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F02AtanDown ^ 2) 5 q11EdgeS001G011082F02AtanP5 q11EdgeS001G011082F02AtanP6 q11EdgeS001G011082F02AtanP5_exact hBridge19
def q11EdgeS001G011082F02AtanSeries : QI := ⟨((2849482887486900050336187141075763688352816261956414281894620325509617297847720910975554731275806470103750904890803116566219629156433435708027285847003234878523 : Rat) / (45045 * 2 ^ 520)), ((2849482887627519213785845154971653703124935118924686818460061297304357298352117615925635672557773523099198951465150799408744654450657950119245467760631323507653 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G011082F02AtanShifted : QI := ⟨((2849482887486900050336187141075763688352816261956414281894620325509617297847720910975554731275806470103750904890803116566219629156433435708027285847003234878523 : Rat) / (45045 * 2 ^ 520)), ((2849482887627519213785845154971653703124935118924686818460061297304357298352117615925635672557773523099198951465150799408744654450657950119245467760631323507653 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G011082F02AtanPositive : QI := ⟨((4577925022792709752552938658988079582607411085206797626594111082314039320989831153582221607772746987755312680120660729672131737591712617237410487752949716819655140532122561807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4577925022795391850259213073821097853124770211501979395588350798930328993477468305705627310802805573783699745895737323718055081367667772658418093911916662070747545713262187249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G011082F02AtanValue : QI := ⟨((853422497859 : Rat) / 549755813888), ((213355624465 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_46fe4debbf59ac6b : q11EdgeS001G011082F02AtanSeries.lo = N3.frac (2849482887486900050336187141075763688352816261956414281894620325509617297847720910975554731275806470103750904890803116566219629156433435708027285847003234878523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_540c4db5d6768a00 : q11EdgeS001G011082F02AtanSeries.hi = N3.frac (2849482887627519213785845154971653703124935118924686818460061297304357298352117615925635672557773523099198951465150799408744654450657950119245467760631323507653) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F02AtanSeries_exact : atser q11EdgeS001G011082F02AtanRatio = q11EdgeS001G011082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G011082F02AtanRatio q11EdgeS001G011082F02AtanDown q11EdgeS001G011082F02AtanUp q11EdgeS001G011082F02AtanH0 q11EdgeS001G011082F02AtanP6 q11EdgeS001G011082F02AtanSeries
    q11EdgeS001G011082F02AtanDown_exact q11EdgeS001G011082F02AtanUp_exact q11EdgeS001G011082F02AtanH0_exact q11EdgeS001G011082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082F02AtanDown = N3.frac (20266125037) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G011082F02AtanUp = N3.frac (10133062519) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G011082F02AtanH0 = N3.frac (8946482771420956089265917773502375257337665415915388623531441018761450101647578795260453432274022471810048462530548460757613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8b482221f91d2097
  have hBridge7 : q11EdgeS001G011082F02AtanP6 = N3.frac (4800081527549076447884898907524780853875081732279691387485368816093279474689670975736908827367343557059414987842236005535281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9579fc3e2ef64fce
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (20266125037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20266125037 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G011082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (20266125037 : Int) * (8946482771420956089265917773502375257337665415915388623531441018761450101647578795260453432274022471810048462530548460757613 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (181310538486983386267149623140359782381700179048611875656935504187010210635426191573058172239781150660650249854673704537901672807656681 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanH0) = N3.frac (181310538486983386267149623140359782381700179048611875656935504187010210635426191573058172239781150660650249854673704537901672807656681) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (20266125037 : Int) * (4800081527549076447884898907524780853875081732279691387485368816093279474689670975736908827367343557059414987842236005535281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (97279052425103543446707175444001908960656032364974784714550501435007059689446548766673987511295632057902448181682589717841428860930397 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanP6) = N3.frac (97279052425103543446707175444001908960656032364974784714550501435007059689446548766673987511295632057902448181682589717841428860930397) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (97279052425103543446707175444001908960656032364974784714550501435007059689446548766673987511295632057902448181682589717841428860930397 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (97279052425103543446707175444001908960656032364974784714550501435007059689446548766673987511295632057902448181682589717841428860930397 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanP6) / (13 : Rat)) = N3.frac (97279052425103543446707175444001908960656032364974784714550501435007059689446548766673987511295632057902448181682589717841428860930397) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((181310538486983386267149623140359782381700179048611875656935504187010210635426191573058172239781150660650249854673704537901672807656681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (97279052425103543446707175444001908960656032364974784714550501435007059689446548766673987511295632057902448181682589717841428860930397 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2849482887486900050336187141075763688352816261956414281894620325509617297847720910975554731275806470103750904890803116566219629156433435708027285847003234878523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanH0) - ((q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanP6) / (13 : Rat))) = N3.frac (2849482887486900050336187141075763688352816261956414281894620325509617297847720910975554731275806470103750904890803116566219629156433435708027285847003234878523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((181310538486983386267149623140359782381700179048611875656935504187010210635426191573058172239781150660650249854673704537901672807656681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (97279052425103543446707175444001908960656032364974784714550501435007059689446548766673987511295632057902448181682589717841428860930397 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2849482887486900050336861284909069655908901942682241215123717671813906573105792745950499330199454334686703955624256395296380893122332496054771926949009482529733 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanH0) + ((q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanP6) / (13 : Rat))) = N3.frac (2849482887486900050336861284909069655908901942682241215123717671813906573105792745950499330199454334686703955624256395296380893122332496054771926949009482529733) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10133062519 : Int) * 1099511627776 - (20266125037 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G011082F02AtanUp - q11EdgeS001G011082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2849482887486900050336861284909069655908901942682241215123717671813906573105792745950499330199454334686703955624256395296380893122332496054771926949009482529733 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2849482887627519213785845154971653703124935118924686818460061297304357298352117615925635672557773523099198951465150799408744654450657950119245467760631323507653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanH0) + ((q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G011082F02AtanUp - q11EdgeS001G011082F02AtanDown)) = N3.frac (2849482887627519213785845154971653703124935118924686818460061297304357298352117615925635672557773523099198951465150799408744654450657950119245467760631323507653) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G011082F02AtanSeries.lo = N3.frac (2849482887486900050336187141075763688352816261956414281894620325509617297847720910975554731275806470103750904890803116566219629156433435708027285847003234878523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46fe4debbf59ac6b
  have hBridge52 : q11EdgeS001G011082F02AtanSeries.hi = N3.frac (2849482887627519213785845154971653703124935118924686818460061297304357298352117615925635672557773523099198951465150799408744654450657950119245467760631323507653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_540c4db5d6768a00
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2849482887486900050336187141075763688352816261956414281894620325509617297847720910975554731275806470103750904890803116566219629156433435708027285847003234878523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2849482887486900050336187141075763688352816261956414281894620325509617297847720910975554731275806470103750904890803116566219629156433435708027285847003234878523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanH0) - ((q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanP6) / (13 : Rat))) = q11EdgeS001G011082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2849482887627519213785845154971653703124935118924686818460061297304357298352117615925635672557773523099198951465150799408744654450657950119245467760631323507653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2849482887627519213785845154971653703124935118924686818460061297304357298352117615925635672557773523099198951465150799408744654450657950119245467760631323507653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanH0) + ((q11EdgeS001G011082F02AtanDown * q11EdgeS001G011082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G011082F02AtanUp - q11EdgeS001G011082F02AtanDown)) = q11EdgeS001G011082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5a55f3cac1ae2700 : q11EdgeS001G011082F02AtanShifted.lo = N3.frac (2849482887486900050336187141075763688352816261956414281894620325509617297847720910975554731275806470103750904890803116566219629156433435708027285847003234878523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_37ef930ad051b4e0 : q11EdgeS001G011082F02AtanShifted.hi = N3.frac (2849482887627519213785845154971653703124935118924686818460061297304357298352117615925635672557773523099198951465150799408744654450657950119245467760631323507653) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F02AtanShifted_exact : atanS q11EdgeS001G011082F02AtanReduced = q11EdgeS001G011082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G011082F02AtanReduced q11EdgeS001G011082F02AtanRatio q11EdgeS001G011082F02AtanIndex q11EdgeS001G011082F02AtanSeries q11EdgeS001G011082F02AtanShifted
    q11EdgeS001G011082F02AtanIndex_exact q11EdgeS001G011082F02AtanRatio_exact q11EdgeS001G011082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082F02AtanSeries.lo = N3.frac (2849482887486900050336187141075763688352816261956414281894620325509617297847720910975554731275806470103750904890803116566219629156433435708027285847003234878523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46fe4debbf59ac6b
  have hBridge5 : q11EdgeS001G011082F02AtanSeries.hi = N3.frac (2849482887627519213785845154971653703124935118924686818460061297304357298352117615925635672557773523099198951465150799408744654450657950119245467760631323507653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_540c4db5d6768a00
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2849482887486900050336187141075763688352816261956414281894620325509617297847720910975554731275806470103750904890803116566219629156433435708027285847003234878523 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2849482887486900050336187141075763688352816261956414281894620325509617297847720910975554731275806470103750904890803116566219629156433435708027285847003234878523 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G011082F02AtanSeries.lo) = N3.frac (2849482887486900050336187141075763688352816261956414281894620325509617297847720910975554731275806470103750904890803116566219629156433435708027285847003234878523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2849482887627519213785845154971653703124935118924686818460061297304357298352117615925635672557773523099198951465150799408744654450657950119245467760631323507653 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2849482887627519213785845154971653703124935118924686818460061297304357298352117615925635672557773523099198951465150799408744654450657950119245467760631323507653 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G011082F02AtanSeries.hi) = N3.frac (2849482887627519213785845154971653703124935118924686818460061297304357298352117615925635672557773523099198951465150799408744654450657950119245467760631323507653) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G011082F02AtanShifted.lo = N3.frac (2849482887486900050336187141075763688352816261956414281894620325509617297847720910975554731275806470103750904890803116566219629156433435708027285847003234878523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a55f3cac1ae2700
  have hBridge17 : q11EdgeS001G011082F02AtanShifted.hi = N3.frac (2849482887627519213785845154971653703124935118924686818460061297304357298352117615925635672557773523099198951465150799408744654450657950119245467760631323507653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37ef930ad051b4e0
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2849482887486900050336187141075763688352816261956414281894620325509617297847720910975554731275806470103750904890803116566219629156433435708027285847003234878523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2849482887486900050336187141075763688352816261956414281894620325509617297847720910975554731275806470103750904890803116566219629156433435708027285847003234878523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G011082F02AtanSeries.lo) = q11EdgeS001G011082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2849482887627519213785845154971653703124935118924686818460061297304357298352117615925635672557773523099198951465150799408744654450657950119245467760631323507653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2849482887627519213785845154971653703124935118924686818460061297304357298352117615925635672557773523099198951465150799408744654450657950119245467760631323507653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G011082F02AtanSeries.hi) = q11EdgeS001G011082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G011082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_548765bf3b76c414 : q11EdgeS001G011082F02AtanPositive.lo = N3.frac (4577925022792709752552938658988079582607411085206797626594111082314039320989831153582221607772746987755312680120660729672131737591712617237410487752949716819655140532122561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fb6ed9a0c1be6328 : q11EdgeS001G011082F02AtanPositive.hi = N3.frac (4577925022795391850259213073821097853124770211501979395588350798930328993477468305705627310802805573783699745895737323718055081367667772658418093911916662070747545713262187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F02AtanPositive_exact : atanP q11EdgeS001G011082F02AtanMagnitude = q11EdgeS001G011082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G011082F02AtanMagnitude q11EdgeS001G011082F02AtanReduced q11EdgeS001G011082F02AtanShifted q11EdgeS001G011082F02AtanPositive
    q11EdgeS001G011082F02AtanReduced_exact q11EdgeS001G011082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082F02AtanMagnitude = N3.frac (24550350466340876217029) (452510423450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt7 : (1 : Int) * 452510423450000000000 < (24550350466340876217029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24097840042890876217028 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G011082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G011082F02AtanShifted.lo = N3.frac (2849482887486900050336187141075763688352816261956414281894620325509617297847720910975554731275806470103750904890803116566219629156433435708027285847003234878523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a55f3cac1ae2700
  have hBridge24 : q11EdgeS001G011082F02AtanShifted.hi = N3.frac (2849482887627519213785845154971653703124935118924686818460061297304357298352117615925635672557773523099198951465150799408744654450657950119245467760631323507653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37ef930ad051b4e0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2849482887627519213785845154971653703124935118924686818460061297304357298352117615925635672557773523099198951465150799408744654450657950119245467760631323507653 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4577925022792709752552938658988079582607411085206797626594111082314039320989831153582221607772746987755312680120660729672131737591712617237410487752949716819655140532122561807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G011082F02AtanShifted.hi) = N3.frac (4577925022792709752552938658988079582607411085206797626594111082314039320989831153582221607772746987755312680120660729672131737591712617237410487752949716819655140532122561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2849482887486900050336187141075763688352816261956414281894620325509617297847720910975554731275806470103750904890803116566219629156433435708027285847003234878523 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4577925022795391850259213073821097853124770211501979395588350798930328993477468305705627310802805573783699745895737323718055081367667772658418093911916662070747545713262187249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G011082F02AtanShifted.lo) = N3.frac (4577925022795391850259213073821097853124770211501979395588350798930328993477468305705627310802805573783699745895737323718055081367667772658418093911916662070747545713262187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G011082F02AtanPositive.lo = N3.frac (4577925022792709752552938658988079582607411085206797626594111082314039320989831153582221607772746987755312680120660729672131737591712617237410487752949716819655140532122561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_548765bf3b76c414
  have hBridge46 : q11EdgeS001G011082F02AtanPositive.hi = N3.frac (4577925022795391850259213073821097853124770211501979395588350798930328993477468305705627310802805573783699745895737323718055081367667772658418093911916662070747545713262187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb6ed9a0c1be6328
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4577925022792709752552938658988079582607411085206797626594111082314039320989831153582221607772746987755312680120660729672131737591712617237410487752949716819655140532122561807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4577925022792709752552938658988079582607411085206797626594111082314039320989831153582221607772746987755312680120660729672131737591712617237410487752949716819655140532122561807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G011082F02AtanShifted.hi) = q11EdgeS001G011082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4577925022795391850259213073821097853124770211501979395588350798930328993477468305705627310802805573783699745895737323718055081367667772658418093911916662070747545713262187249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4577925022795391850259213073821097853124770211501979395588350798930328993477468305705627310802805573783699745895737323718055081367667772658418093911916662070747545713262187249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G011082F02AtanShifted.lo) = q11EdgeS001G011082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G011082F02AtanValue_exact : atanI q11EdgeS001G011082F02AtanArgument = q11EdgeS001G011082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G011082F02AtanArgument q11EdgeS001G011082F02AtanMagnitude q11EdgeS001G011082F02AtanPositive q11EdgeS001G011082F02AtanValue
    q11EdgeS001G011082F02AtanMagnitude_exact q11EdgeS001G011082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082F02AtanArgument = N3.frac (24550350466340876217029) (452510423450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt7 : (0 : Int) * 452510423450000000000 ≤ (24550350466340876217029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24550350466340876217029 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G011082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G011082F02AtanPositive.lo = N3.frac (4577925022792709752552938658988079582607411085206797626594111082314039320989831153582221607772746987755312680120660729672131737591712617237410487752949716819655140532122561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_548765bf3b76c414
  have hBridge10 : q11EdgeS001G011082F02AtanPositive.hi = N3.frac (4577925022795391850259213073821097853124770211501979395588350798930328993477468305705627310802805573783699745895737323718055081367667772658418093911916662070747545713262187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb6ed9a0c1be6328
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1706844995718 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4577925022792709752552938658988079582607411085206797626594111082314039320989831153582221607772746987755312680120660729672131737591712617237410487752949716819655140532122561807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 939634536746558986942578344579388357912338180915694497388299589793350594175079536258782391233946783368588160511022130772280692278927225440662310570435426240112748749737951232 rfl
  have hInt13 : (4577925022792709752552938658988079582607411085206797626594111082314039320989831153582221607772746987755312680120660729672131737591712617237410487752949716819655140532122561807 : Int) * 1099511627776 < ((1706844995718 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2009363061907075223752304253292595718319634638364502571457197603724456343005891770235555634942460271808645653219496737199923134143260925161081359934833412159887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G011082F02AtanPositive.lo) = N3.frac (1706844995718) 1099511627776 := root129_rdn_cert (1706844995718 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1706844995720 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4577925022795391850259213073821097853124770211501979395588350798930328993477468305705627310802805573783699745895737323718055081367667772658418093911916662070747545713262187249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 939634552972982557841493594397246899264836454291214612868414990695392024252847597185815745774333362330199357291628674817368051987882708761787631672050050745878453218101428223 rfl
  have hInt17 : (4577925022795391850259213073821097853124770211501979395588350798930328993477468305705627310802805573783699745895737323718055081367667772658418093911916662070747545713262187249 : Int) * 1099511627776 ≤ (1706844995720 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2009363045680651652853389003474737176967136364988982455977082202822414912928123709308522280402073692847034456438890193154835774434305441839956038833218787654121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G011082F02AtanPositive.hi) = N3.frac (1706844995720) 1099511627776 := root129_rup_cert (1706844995720 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G011082F02AtanValue.lo = N3.frac (853422497859) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G011082F02AtanValue.hi = N3.frac (213355624465) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1706844995718 : Int) * 549755813888 = (853422497859 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G011082F02AtanPositive.lo) = q11EdgeS001G011082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1706844995720 : Int) * 137438953472 = (213355624465 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G011082F02AtanPositive.hi) = q11EdgeS001G011082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G011082F02 : EV := ⟨⟨((3333932646927 : Rat) / 1099511627776), ((3333932647039 : Rat) / 1099511627776)⟩, ⟨((3496221357115 : Rat) / 2199023255552), ((437027669645 : Rat) / 274877906944)⟩, ⟨((853422497859 : Rat) / 549755813888), ((213355624465 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G011082F02AtU_exact : edge q11EdgeS001G011082F02U q11EdgeS001G011082Y = q11EdgeS001G011082F02 := by
  refine q11Edge082_exact q11EdgeS001G011082F02U q11EdgeS001G011082Y q11EdgeS001G011082F02LogArgument q11EdgeS001G011082F02AtanArgument q11EdgeS001G011082F02LogValue q11EdgeS001G011082F02AtanValue q11EdgeS001G011082F02
    q11EdgeS001G011082F02LogArgument_exact q11EdgeS001G011082F02AtanArgument_exact q11EdgeS001G011082F02LogValue_exact q11EdgeS001G011082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082F02U = N3.frac (24550350466340876217029) (5007809373708773605000) := rfl
  have hBridge5 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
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
  have hInt17 : 0 < (5007809373708773605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5007809373708773604999 rfl
  have hInt18 : (0 : Int) * 5007809373708773605000 ≤ (24550350466340876217029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24550350466340876217029 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G011082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001561874741754721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001561874741754720 rfl
  have hInt22 : (0 : Int) * 1001561874741754721 ≤ (90502084690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90502084690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G011082F02LogValue.lo = N3.frac (3496221357115) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G011082F02LogValue.hi = N3.frac (437027669645) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3496221357115 : Int) * (2199023255552 : Int) = (3496221357115 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F02LogValue.lo) = N3.frac (3496221357115) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (437027669645 : Int) * (274877906944 : Int) = (437027669645 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F02LogValue.hi) = N3.frac (437027669645) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G011082F02AtanValue.lo = N3.frac (853422497859) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G011082F02AtanValue.hi = N3.frac (213355624465) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3496221357115 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1297198101563 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F02LogValue.lo) - (1 : Rat)) = N3.frac (1297198101563) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11012289272156889529212427304960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24550350466340876217029 : Int) * (1297198101563 : Int) * (11012289272156889529212427304960000 : Int) = (31846668017643696359955995972116327 : Int) * 5007809373708773605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F02LogValue.lo) - (1 : Rat))) = N3.frac (31846668017643696359955995972116327) (11012289272156889529212427304960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4301675496936284972348604416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (90502084690000000 : Int) * (853422497859 : Int) * (4301675496936284972348604416 : Int) = (603410274824895013114921875 : Int) * 1001561874741754721 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G011082Y * q11EdgeS001G011082F02AtanValue.lo) = N3.frac (603410274824895013114921875) (4301675496936284972348604416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11012289272156889529212427304960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4301675496936284972348604416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11012289272156889529212427304960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((31846668017643696359955995972116327 : Int) * 4301675496936284972348604416 + (603410274824895013114921875 : Int) * 11012289272156889529212427304960000) * (11012289272156889529212427304960000 : Int) = (33391398321195427593530195972116327 : Int) * 11012289272156889529212427304960000 * 4301675496936284972348604416 := rfl
  have hBridge57 : ((q11EdgeS001G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082F02AtanValue.lo)) = N3.frac (33391398321195427593530195972116327) (11012289272156889529212427304960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((437027669645 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (162149762701 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F02LogValue.hi) - (1 : Rat)) = N3.frac (162149762701) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (33574052659014907101257400320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24550350466340876217029 : Int) * (162149762701 : Int) * (33574052659014907101257400320000 : Int) = (97093500057159945521162607932569 : Int) * 5007809373708773605000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F02LogValue.hi) - (1 : Rat))) = N3.frac (97093500057159945521162607932569) (33574052659014907101257400320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075418874234071243087151104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (90502084690000000 : Int) * (213355624465 : Int) * (1075418874234071243087151104 : Int) = (150852568706400515162890625 : Int) * 1001561874741754721 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G011082Y * q11EdgeS001G011082F02AtanValue.hi) = N3.frac (150852568706400515162890625) (1075418874234071243087151104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (33574052659014907101257400320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075418874234071243087151104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1376536159019611191151553413120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((97093500057159945521162607932569 : Int) * 1075418874234071243087151104 + (150852568706400515162890625 : Int) * 33574052659014907101257400320000) * (1376536159019611191151553413120000 : Int) = (4173924790287750425776166925235329 : Int) * 33574052659014907101257400320000 * 1075418874234071243087151104 := rfl
  have hBridge77 : ((q11EdgeS001G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082F02AtanValue.hi)) = N3.frac (4173924790287750425776166925235329) (1376536159019611191151553413120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11012289272156889529212427304960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3333932646927 : Int) * 11012289272156889529212427304960000 ≤ (33391398321195427593530195972116327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6553285024413605022039571538378752 rfl
  have hInt80 : (33391398321195427593530195972116327 : Int) * 1099511627776 < ((3333932646927 : Int)+1) * 11012289272156889529212427304960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4459004247743284507172855766581247 rfl
  have hBridge81 : (rdn ((q11EdgeS001G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082F02AtanValue.lo))) = N3.frac (3333932646927) 1099511627776 := root129_rdn_cert (3333932646927 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1376536159019611191151553413120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3333932647039 : Int)-1) * 1376536159019611191151553413120000 < (4173924790287750425776166925235329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110268608923690162584322314338303 rfl
  have hInt84 : (4173924790287750425776166925235329 : Int) * 1099511627776 ≤ (3333932647039 : Int) * 1376536159019611191151553413120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1266267550095921028567231098781696 rfl
  have hBridge85 : (rup ((q11EdgeS001G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082F02AtanValue.hi))) = N3.frac (3333932647039) 1099511627776 := root129_rup_cert (3333932647039 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G011082F02.g.lo = N3.frac (3333932646927) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3333932646927 : Int) * 1099511627776 = (3333932646927 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082F02AtanValue.lo))) = q11EdgeS001G011082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G011082F02.g.hi = N3.frac (3333932647039) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3333932647039 : Int) * 1099511627776 = (3333932647039 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082F02AtanValue.hi))) = q11EdgeS001G011082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G011082F02.l.lo = N3.frac (3496221357115) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3496221357115 : Int) * 2199023255552 = (3496221357115 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F02LogValue.lo) = q11EdgeS001G011082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G011082F02.l.hi = N3.frac (437027669645) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (437027669645 : Int) * 274877906944 = (437027669645 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F02LogValue.hi) = q11EdgeS001G011082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G011082F02.a.lo = N3.frac (853422497859) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (853422497859 : Int) * 549755813888 = (853422497859 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G011082F02AtanValue.lo = q11EdgeS001G011082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G011082F02.a.hi = N3.frac (213355624465) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (213355624465 : Int) * 137438953472 = (213355624465 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G011082F02AtanValue.hi = q11EdgeS001G011082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G011082F02_exact : edge (q11EdgeS001G011082X + frequencyEdge 2) q11EdgeS001G011082Y = q11EdgeS001G011082F02 := by
  rw [q11EdgeS001G011082F02U_exact]
  exact q11EdgeS001G011082F02AtU_exact

end Li2Lean.P0.Q11Data
end
