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
def q11EdgeS001G011082F00U : Rat := ((14534731718923329007029 : Rat) / 5007809373708773605000)
def q11EdgeS001G011082F00LogArgument : Rat := ((211463191824406808643982738946865159131406841 : Rat) / 25078154723405459334410359353144696025000000)
def q11EdgeS001G011082F00AtanArgument : Rat := ((14534731718923329007029 : Rat) / 452510423450000000000)
theorem q11EdgeS001G011082F00U_exact : q11EdgeS001G011082X + frequencyEdge 0 = q11EdgeS001G011082F00U := by
  have hBridge1 : q11EdgeS001G011082X = N3.frac (12030827032068942204529) (5007809373708773605000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030827032068942204529 : Int) * 2 + (1 : Int) * 5007809373708773605000) * (5007809373708773605000 : Int) = (14534731718923329007029 : Int) * 5007809373708773605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G011082X + frequencyEdge 0) = N3.frac (14534731718923329007029) (5007809373708773605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G011082F00U = N3.frac (14534731718923329007029) (5007809373708773605000) := rfl
  have hInt9 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14534731718923329007029 : Int) * 5007809373708773605000 = (14534731718923329007029 : Int) * 5007809373708773605000 := rfl
  have hBridge12 : (q11EdgeS001G011082X + frequencyEdge 0) = q11EdgeS001G011082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G011082F00LogArgument_exact : q11EdgeS001G011082F00U ^ 2 + q11EdgeS001G011082Y ^ 2 = q11EdgeS001G011082F00LogArgument := by
  have hBridge1 : q11EdgeS001G011082F00U = N3.frac (14534731718923329007029) (5007809373708773605000) := rfl
  have hInt2 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14534731718923329007029 : Int) * (14534731718923329007029 : Int) * (25078154723405459334410359353144696025000000 : Int) = (211258426141075910334080238946865159131406841 : Int) * 5007809373708773605000 * 5007809373708773605000 := rfl
  have hBridge6 : (q11EdgeS001G011082F00U * q11EdgeS001G011082F00U) = N3.frac (211258426141075910334080238946865159131406841) (25078154723405459334410359353144696025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F00U ^ 2) = (q11EdgeS001G011082F00U * q11EdgeS001G011082F00U) := pow_two q11EdgeS001G011082F00U
  have hBridge8 : (q11EdgeS001G011082F00U ^ 2) = N3.frac (211258426141075910334080238946865159131406841) (25078154723405459334410359353144696025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((211258426141075910334080238946865159131406841 : Int) * 1003126188936218373376414374125787841 + (8190627333235932396100000000000000 : Int) * 25078154723405459334410359353144696025000000) * (25078154723405459334410359353144696025000000 : Int) = (211463191824406808643982738946865159131406841 : Int) * 25078154723405459334410359353144696025000000 * 1003126188936218373376414374125787841 := rfl
  have hBridge21 : ((q11EdgeS001G011082F00U ^ 2) + (q11EdgeS001G011082Y ^ 2)) = N3.frac (211463191824406808643982738946865159131406841) (25078154723405459334410359353144696025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G011082F00LogArgument = N3.frac (211463191824406808643982738946865159131406841) (25078154723405459334410359353144696025000000) := rfl
  have hInt23 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211463191824406808643982738946865159131406841 : Int) * 25078154723405459334410359353144696025000000 = (211463191824406808643982738946865159131406841 : Int) * 25078154723405459334410359353144696025000000 := rfl
  have hBridge26 : ((q11EdgeS001G011082F00U ^ 2) + (q11EdgeS001G011082Y ^ 2)) = q11EdgeS001G011082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G011082F00AtanArgument_exact : q11EdgeS001G011082F00U / q11EdgeS001G011082Y = q11EdgeS001G011082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G011082F00U = N3.frac (14534731718923329007029) (5007809373708773605000) := rfl
  have hBridge2 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (90502084690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14534731718923329007029 : Int) * 1001561874741754721 * (452510423450000000000 : Int) = (14534731718923329007029 : Int) * 5007809373708773605000 * (90502084690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G011082F00U / q11EdgeS001G011082Y) = N3.frac (14534731718923329007029) (452510423450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G011082F00AtanArgument = N3.frac (14534731718923329007029) (452510423450000000000) := rfl
  have hInt10 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14534731718923329007029 : Int) * 452510423450000000000 = (14534731718923329007029 : Int) * 452510423450000000000 := rfl
  have hBridge13 : (q11EdgeS001G011082F00U / q11EdgeS001G011082Y) = q11EdgeS001G011082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G011082F00LogK : Int := 3
def q11EdgeS001G011082F00LogDown : Rat := ((18107941019 : Rat) / 17179869184)
def q11EdgeS001G011082F00LogUp : Rat := ((1158908225217 : Rat) / 1099511627776)
def q11EdgeS001G011082F00LogY : Rat := ((928071835 : Rat) / 35287810203)
theorem q11EdgeS001G011082F00LogK_exact : logRed q11EdgeS001G011082F00LogArgument = q11EdgeS001G011082F00LogK := by
  have hBridge1 : q11EdgeS001G011082F00LogArgument = N3.frac (211463191824406808643982738946865159131406841) (25078154723405459334410359353144696025000000) := rfl
  have hInt2 : (25078154723405459334410359353144696025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3942345515731704498833700780321289709834761 : Int) * 211463191824406808643982738946865159131406841 + (-33242516254722962372320290376704262831890543 : Int) * 25078154723405459334410359353144696025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G011082F00LogArgument.num = (211463191824406808643982738946865159131406841 : Int) ∧ q11EdgeS001G011082F00LogArgument.den = (25078154723405459334410359353144696025000000 : Nat) := N3.canonical hInt2 (3942345515731704498833700780321289709834761) (-33242516254722962372320290376704262831890543) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 211463191824406808643982738946865159131406841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (211463191824406808643982738946865159131406841 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 211463191824406808643982738946865159131406841 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25078154723405459334410359353144696025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25078154723405459334410359353144696025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25078154723405459334410359353144696025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (200625237787243674675282874825157568200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211463191824406808643982738946865159131406841 : Int) * 1 * (200625237787243674675282874825157568200000000 : Int) = (211463191824406808643982738946865159131406841 : Int) * 25078154723405459334410359353144696025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G011082F00LogArgument / pow2z (3 : Int)) = N3.frac (211463191824406808643982738946865159131406841) (200625237787243674675282874825157568200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (200625237787243674675282874825157568200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200625237787243674675282874825157568199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (211463191824406808643982738946865159131406841 : Int) * 3 ≤ (4 : Int) * 200625237787243674675282874825157568200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168111375675754272769183282460034795405779477 rfl
  have hBridge42 : (q11EdgeS001G011082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (200625237787243674675282874825157568200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200625237787243674675282874825157568199999999 rfl
  have hInt45 : (2 : Int) * 200625237787243674675282874825157568200000000 ≤ (211463191824406808643982738946865159131406841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233139099898733076581382467190280340994220523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G011082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G011082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G011082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 211463191824406808643982738946865159131406841 : Int) - (Nat.log2 25078154723405459334410359353144696025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G011082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G011082F00LogDown_exact : rdn (q11EdgeS001G011082F00LogArgument / pow2z q11EdgeS001G011082F00LogK) = q11EdgeS001G011082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G011082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G011082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G011082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F00LogArgument = N3.frac (211463191824406808643982738946865159131406841) (25078154723405459334410359353144696025000000) := rfl
  have hInt10 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200625237787243674675282874825157568200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211463191824406808643982738946865159131406841 : Int) * 1 * (200625237787243674675282874825157568200000000 : Int) = (211463191824406808643982738946865159131406841 : Int) * 25078154723405459334410359353144696025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082F00LogArgument / pow2z q11EdgeS001G011082F00LogK) = N3.frac (211463191824406808643982738946865159131406841) (200625237787243674675282874825157568200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200625237787243674675282874825157568200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1158908225216 : Int) * 200625237787243674675282874825157568200000000 ≤ (211463191824406808643982738946865159131406841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9519315308647000732939418741926301612015616 rfl
  have hInt18 : (211463191824406808643982738946865159131406841 : Int) * 1099511627776 < ((1158908225216 : Int)+1) * 200625237787243674675282874825157568200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 191105922478596673942343456083231266587984383 rfl
  have hBridge19 : (rdn (q11EdgeS001G011082F00LogArgument / pow2z q11EdgeS001G011082F00LogK)) = N3.frac (1158908225216) 1099511627776 := root129_rdn_cert (1158908225216 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G011082F00LogDown = N3.frac (18107941019) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1158908225216 : Int) * 17179869184 = (18107941019 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G011082F00LogArgument / pow2z q11EdgeS001G011082F00LogK)) = q11EdgeS001G011082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G011082F00LogUp_exact : rup (q11EdgeS001G011082F00LogArgument / pow2z q11EdgeS001G011082F00LogK) = q11EdgeS001G011082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G011082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G011082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G011082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F00LogArgument = N3.frac (211463191824406808643982738946865159131406841) (25078154723405459334410359353144696025000000) := rfl
  have hInt10 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200625237787243674675282874825157568200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211463191824406808643982738946865159131406841 : Int) * 1 * (200625237787243674675282874825157568200000000 : Int) = (211463191824406808643982738946865159131406841 : Int) * 25078154723405459334410359353144696025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082F00LogArgument / pow2z q11EdgeS001G011082F00LogK) = N3.frac (211463191824406808643982738946865159131406841) (200625237787243674675282874825157568200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200625237787243674675282874825157568200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1158908225217 : Int)-1) * 200625237787243674675282874825157568200000000 < (211463191824406808643982738946865159131406841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9519315308647000732939418741926301612015615 rfl
  have hInt18 : (211463191824406808643982738946865159131406841 : Int) * 1099511627776 ≤ (1158908225217 : Int) * 200625237787243674675282874825157568200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 191105922478596673942343456083231266587984384 rfl
  have hBridge19 : (rup (q11EdgeS001G011082F00LogArgument / pow2z q11EdgeS001G011082F00LogK)) = N3.frac (1158908225217) 1099511627776 := root129_rup_cert (1158908225217 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G011082F00LogUp = N3.frac (1158908225217) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1158908225217 : Int) * 1099511627776 = (1158908225217 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G011082F00LogArgument / pow2z q11EdgeS001G011082F00LogK)) = q11EdgeS001G011082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G011082F00LogY_exact : logCoordinate q11EdgeS001G011082F00LogDown = q11EdgeS001G011082F00LogY := by
  have hBridge1 : q11EdgeS001G011082F00LogDown = N3.frac (18107941019) (17179869184) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((18107941019 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (928071835 : Int) * 17179869184 * 1 := rfl
  have hBridge7 : (q11EdgeS001G011082F00LogDown - (1 : Rat)) = N3.frac (928071835) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((18107941019 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (35287810203 : Int) * 17179869184 * 1 := rfl
  have hBridge13 : (q11EdgeS001G011082F00LogDown + (1 : Rat)) = N3.frac (35287810203) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (35287810203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35287810203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (928071835 : Int) * 17179869184 * (35287810203 : Int) = (928071835 : Int) * 17179869184 * (35287810203 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G011082F00LogDown - (1 : Rat)) / (q11EdgeS001G011082F00LogDown + (1 : Rat))) = N3.frac (928071835) (35287810203) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G011082F00LogDown = ((q11EdgeS001G011082F00LogDown - (1 : Rat)) / (q11EdgeS001G011082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G011082F00LogDown = N3.frac (928071835) (35287810203) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G011082F00LogY = N3.frac (928071835) (35287810203) := rfl
  have hInt23 : (35287810203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (35287810203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (928071835 : Int) * 35287810203 = (928071835 : Int) * 35287810203 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G011082F00LogDown = q11EdgeS001G011082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G011082F00LogH0 : Rat := ((25620964087386618141255882565149234463989141513798830460244800622449559181479548671321996898362814926814172 : Rat) / 25615055711608036690728328880055836682232008485513339757023789557858093480414952758429434738805234738603197)
def q11EdgeS001G011082F00LogH1 : Rat := ((6859696846304829773323483336628093526924103336487837598632969614487002512723898509751 : Rat) / 20570549208186979000813169950795420036329958158520110344934082493560503107563374713733)
def q11EdgeS001G011082F00LogH2 : Rat := ((16527649800460120984475635578530907035103826575055029028155554912 : Rat) / 82597418387554623997514940037188667882369358774488025915001205185)
def q11EdgeS001G011082F00LogH3 : Rat := ((1896193808261389539832692315814466433918799 : Rat) / 13266215608037321604283068401022322931105493)
def q11EdgeS001G011082F00LogH4 : Rat := ((169200949310256078004 : Rat) / 1521947226461384434811)
def q11EdgeS001G011082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G011082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G011082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G011082F00LogP1 : Rat := ((861317330920267225 : Rat) / 1245229548922950901209)
def q11EdgeS001G011082F00LogP2 : Rat := ((741867544543613119093910265409200625 : Rat) / 1550596629510855771929189813106505277661681)
def q11EdgeS001G011082F00LogP3 : Rat := ((638983373362677306825653545643991354106469798637015625 : Rat) / 1930848741527250950591258338531683145302140854468551255155872329)
def q11EdgeS001G011082F00LogP4 : Rat := ((550367453647169795392272651162033510923275864055225253431276401500390625 : Rat) / 2404349907450426116978162721521542601648956148398454455901386265481097765819095745761)
def q11EdgeS001G011082F00LogP5 : Rat := ((474041026200764179522115659240368640127239406535859855157579719357446909298781566884765625 : Rat) / 2993967550707432859955259219746786105715429563241818932639144234035361575632916556180063800639572891525049)
def q11EdgeS001G011082F00LogP6 : Rat := ((408299751433946666783558879936323349188304362335169615261915905033873313583335161747619154238976406494140625 : Rat) / 3728176862657368749558362302018689921157206976712862865278682065130356146435417474178388003173064025906201307769741972947884241)
theorem q11EdgeS001G011082F00LogH6_exact : hsum (q11EdgeS001G011082F00LogY ^ 2) 6 0 = q11EdgeS001G011082F00LogH6 := by
  have hBridge1 : q11EdgeS001G011082F00LogY = N3.frac (928071835) (35287810203) := rfl
  have hInt2 : (35287810203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35287810203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245229548922950901209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (928071835 : Int) * (928071835 : Int) * (1245229548922950901209 : Int) = (861317330920267225 : Int) * 35287810203 * 35287810203 := rfl
  have hBridge6 : (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogY) = N3.frac (861317330920267225) (1245229548922950901209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F00LogY ^ 2) = (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogY) := pow_two q11EdgeS001G011082F00LogY
  have hBridge8 : (q11EdgeS001G011082F00LogY ^ 2) = N3.frac (861317330920267225) (1245229548922950901209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G011082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G011082F00LogH5_exact : hsum (q11EdgeS001G011082F00LogY ^ 2) 5 1 = q11EdgeS001G011082F00LogH5 := by
  have hBridge1 : q11EdgeS001G011082F00LogY = N3.frac (928071835) (35287810203) := rfl
  have hInt2 : (35287810203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35287810203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245229548922950901209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (928071835 : Int) * (928071835 : Int) * (1245229548922950901209 : Int) = (861317330920267225 : Int) * 35287810203 * 35287810203 := rfl
  have hBridge6 : (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogY) = N3.frac (861317330920267225) (1245229548922950901209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F00LogY ^ 2) = (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogY) := pow_two q11EdgeS001G011082F00LogY
  have hBridge8 : (q11EdgeS001G011082F00LogY ^ 2) = N3.frac (861317330920267225) (1245229548922950901209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1245229548922950901209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (861317330920267225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1245229548922950901209 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G011082F00LogY ^ 2) * q11EdgeS001G011082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G011082F00LogY ^ 2) * q11EdgeS001G011082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G011082F00LogY ^ 2) * q11EdgeS001G011082F00LogH6)) = q11EdgeS001G011082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082F00LogY ^ 2) 5 0 q11EdgeS001G011082F00LogH6 q11EdgeS001G011082F00LogH5 q11EdgeS001G011082F00LogH6_exact hBridge32
theorem q11EdgeS001G011082F00LogH4_exact : hsum (q11EdgeS001G011082F00LogY ^ 2) 4 2 = q11EdgeS001G011082F00LogH4 := by
  have hBridge1 : q11EdgeS001G011082F00LogY = N3.frac (928071835) (35287810203) := rfl
  have hInt2 : (35287810203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35287810203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245229548922950901209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (928071835 : Int) * (928071835 : Int) * (1245229548922950901209 : Int) = (861317330920267225 : Int) * 35287810203 * 35287810203 := rfl
  have hBridge6 : (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogY) = N3.frac (861317330920267225) (1245229548922950901209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F00LogY ^ 2) = (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogY) := pow_two q11EdgeS001G011082F00LogY
  have hBridge8 : (q11EdgeS001G011082F00LogY ^ 2) = N3.frac (861317330920267225) (1245229548922950901209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F00LogH4 = N3.frac (169200949310256078004) (1521947226461384434811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1245229548922950901209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13697525038152459913299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (861317330920267225 : Int) * (1 : Int) * (13697525038152459913299 : Int) = (861317330920267225 : Int) * 1245229548922950901209 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G011082F00LogY ^ 2) * q11EdgeS001G011082F00LogH5) = N3.frac (861317330920267225) (13697525038152459913299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13697525038152459913299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1521947226461384434811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13697525038152459913299 + (861317330920267225 : Int) * 9) * (1521947226461384434811 : Int) = (169200949310256078004 : Int) * 9 * 13697525038152459913299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G011082F00LogY ^ 2) * q11EdgeS001G011082F00LogH5)) = N3.frac (169200949310256078004) (1521947226461384434811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1521947226461384434811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1521947226461384434811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (169200949310256078004 : Int) * 1521947226461384434811 = (169200949310256078004 : Int) * 1521947226461384434811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G011082F00LogY ^ 2) * q11EdgeS001G011082F00LogH5)) = q11EdgeS001G011082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082F00LogY ^ 2) 4 1 q11EdgeS001G011082F00LogH5 q11EdgeS001G011082F00LogH4 q11EdgeS001G011082F00LogH5_exact hBridge32
theorem q11EdgeS001G011082F00LogH3_exact : hsum (q11EdgeS001G011082F00LogY ^ 2) 3 3 = q11EdgeS001G011082F00LogH3 := by
  have hBridge1 : q11EdgeS001G011082F00LogY = N3.frac (928071835) (35287810203) := rfl
  have hInt2 : (35287810203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35287810203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245229548922950901209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (928071835 : Int) * (928071835 : Int) * (1245229548922950901209 : Int) = (861317330920267225 : Int) * 35287810203 * 35287810203 := rfl
  have hBridge6 : (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogY) = N3.frac (861317330920267225) (1245229548922950901209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F00LogY ^ 2) = (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogY) := pow_two q11EdgeS001G011082F00LogY
  have hBridge8 : (q11EdgeS001G011082F00LogY ^ 2) = N3.frac (861317330920267225) (1245229548922950901209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F00LogH3 = N3.frac (1896193808261389539832692315814466433918799) (13266215608037321604283068401022322931105493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082F00LogH4 = N3.frac (169200949310256078004) (1521947226461384434811) := rfl
  have hInt19 : (1245229548922950901209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1521947226461384434811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1895173658291045943469009771574617561586499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (861317330920267225 : Int) * (169200949310256078004 : Int) * (1895173658291045943469009771574617561586499 : Int) = (145735710049085194811792034264124618900 : Int) * 1245229548922950901209 * 1521947226461384434811 := rfl
  have hBridge23 : ((q11EdgeS001G011082F00LogY ^ 2) * q11EdgeS001G011082F00LogH4) = N3.frac (145735710049085194811792034264124618900) (1895173658291045943469009771574617561586499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1895173658291045943469009771574617561586499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13266215608037321604283068401022322931105493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1895173658291045943469009771574617561586499 + (145735710049085194811792034264124618900 : Int) * 7) * (13266215608037321604283068401022322931105493 : Int) = (1896193808261389539832692315814466433918799 : Int) * 7 * 1895173658291045943469009771574617561586499 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G011082F00LogY ^ 2) * q11EdgeS001G011082F00LogH4)) = N3.frac (1896193808261389539832692315814466433918799) (13266215608037321604283068401022322931105493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13266215608037321604283068401022322931105493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13266215608037321604283068401022322931105493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1896193808261389539832692315814466433918799 : Int) * 13266215608037321604283068401022322931105493 = (1896193808261389539832692315814466433918799 : Int) * 13266215608037321604283068401022322931105493 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G011082F00LogY ^ 2) * q11EdgeS001G011082F00LogH4)) = q11EdgeS001G011082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082F00LogY ^ 2) 3 2 q11EdgeS001G011082F00LogH4 q11EdgeS001G011082F00LogH3 q11EdgeS001G011082F00LogH4_exact hBridge32
theorem q11EdgeS001G011082F00LogH2_exact : hsum (q11EdgeS001G011082F00LogY ^ 2) 2 4 = q11EdgeS001G011082F00LogH2 := by
  have hBridge1 : q11EdgeS001G011082F00LogY = N3.frac (928071835) (35287810203) := rfl
  have hInt2 : (35287810203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35287810203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245229548922950901209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (928071835 : Int) * (928071835 : Int) * (1245229548922950901209 : Int) = (861317330920267225 : Int) * 35287810203 * 35287810203 := rfl
  have hBridge6 : (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogY) = N3.frac (861317330920267225) (1245229548922950901209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F00LogY ^ 2) = (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogY) := pow_two q11EdgeS001G011082F00LogY
  have hBridge8 : (q11EdgeS001G011082F00LogY ^ 2) = N3.frac (861317330920267225) (1245229548922950901209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F00LogH2 = N3.frac (16527649800460120984475635578530907035103826575055029028155554912) (82597418387554623997514940037188667882369358774488025915001205185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082F00LogH3 = N3.frac (1896193808261389539832692315814466433918799) (13266215608037321604283068401022322931105493) := rfl
  have hInt19 : (1245229548922950901209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13266215608037321604283068401022322931105493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16519483677510924799502988007437733576473871754897605183000241037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (861317330920267225 : Int) * (1896193808261389539832692315814466433918799 : Int) * (16519483677510924799502988007437733576473871754897605183000241037 : Int) = (1633224589839236994529514218634691725990964031484769031062775 : Int) * 1245229548922950901209 * 13266215608037321604283068401022322931105493 := rfl
  have hBridge23 : ((q11EdgeS001G011082F00LogY ^ 2) * q11EdgeS001G011082F00LogH3) = N3.frac (1633224589839236994529514218634691725990964031484769031062775) (16519483677510924799502988007437733576473871754897605183000241037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16519483677510924799502988007437733576473871754897605183000241037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (82597418387554623997514940037188667882369358774488025915001205185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16519483677510924799502988007437733576473871754897605183000241037 + (1633224589839236994529514218634691725990964031484769031062775 : Int) * 5) * (82597418387554623997514940037188667882369358774488025915001205185 : Int) = (16527649800460120984475635578530907035103826575055029028155554912 : Int) * 5 * 16519483677510924799502988007437733576473871754897605183000241037 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G011082F00LogY ^ 2) * q11EdgeS001G011082F00LogH3)) = N3.frac (16527649800460120984475635578530907035103826575055029028155554912) (82597418387554623997514940037188667882369358774488025915001205185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82597418387554623997514940037188667882369358774488025915001205185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82597418387554623997514940037188667882369358774488025915001205185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16527649800460120984475635578530907035103826575055029028155554912 : Int) * 82597418387554623997514940037188667882369358774488025915001205185 = (16527649800460120984475635578530907035103826575055029028155554912 : Int) * 82597418387554623997514940037188667882369358774488025915001205185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G011082F00LogY ^ 2) * q11EdgeS001G011082F00LogH3)) = q11EdgeS001G011082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082F00LogY ^ 2) 2 3 q11EdgeS001G011082F00LogH3 q11EdgeS001G011082F00LogH2 q11EdgeS001G011082F00LogH3_exact hBridge32
theorem q11EdgeS001G011082F00LogH1_exact : hsum (q11EdgeS001G011082F00LogY ^ 2) 1 5 = q11EdgeS001G011082F00LogH1 := by
  have hBridge1 : q11EdgeS001G011082F00LogY = N3.frac (928071835) (35287810203) := rfl
  have hInt2 : (35287810203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35287810203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245229548922950901209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (928071835 : Int) * (928071835 : Int) * (1245229548922950901209 : Int) = (861317330920267225 : Int) * 35287810203 * 35287810203 := rfl
  have hBridge6 : (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogY) = N3.frac (861317330920267225) (1245229548922950901209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F00LogY ^ 2) = (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogY) := pow_two q11EdgeS001G011082F00LogY
  have hBridge8 : (q11EdgeS001G011082F00LogY ^ 2) = N3.frac (861317330920267225) (1245229548922950901209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F00LogH1 = N3.frac (6859696846304829773323483336628093526924103336487837598632969614487002512723898509751) (20570549208186979000813169950795420036329958158520110344934082493560503107563374713733) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082F00LogH2 = N3.frac (16527649800460120984475635578530907035103826575055029028155554912) (82597418387554623997514940037188667882369358774488025915001205185) := rfl
  have hInt19 : (1245229548922950901209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (82597418387554623997514940037188667882369358774488025915001205185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20570549208186979000813169950795420036329958158520110344934082493560503107563374713733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (861317330920267225 : Int) * (16527649800460120984475635578530907035103826575055029028155554912 : Int) * (20570549208186979000813169950795420036329958158520110344934082493560503107563374713733 : Int) = (2847110242503439719093353029620181480783950314467483654942116633501476869440271840 : Int) * 1245229548922950901209 * 82597418387554623997514940037188667882369358774488025915001205185 := rfl
  have hBridge23 : ((q11EdgeS001G011082F00LogY ^ 2) * q11EdgeS001G011082F00LogH2) = N3.frac (2847110242503439719093353029620181480783950314467483654942116633501476869440271840) (20570549208186979000813169950795420036329958158520110344934082493560503107563374713733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20570549208186979000813169950795420036329958158520110344934082493560503107563374713733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20570549208186979000813169950795420036329958158520110344934082493560503107563374713733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20570549208186979000813169950795420036329958158520110344934082493560503107563374713733 + (2847110242503439719093353029620181480783950314467483654942116633501476869440271840 : Int) * 3) * (20570549208186979000813169950795420036329958158520110344934082493560503107563374713733 : Int) = (6859696846304829773323483336628093526924103336487837598632969614487002512723898509751 : Int) * 3 * 20570549208186979000813169950795420036329958158520110344934082493560503107563374713733 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G011082F00LogY ^ 2) * q11EdgeS001G011082F00LogH2)) = N3.frac (6859696846304829773323483336628093526924103336487837598632969614487002512723898509751) (20570549208186979000813169950795420036329958158520110344934082493560503107563374713733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20570549208186979000813169950795420036329958158520110344934082493560503107563374713733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20570549208186979000813169950795420036329958158520110344934082493560503107563374713733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6859696846304829773323483336628093526924103336487837598632969614487002512723898509751 : Int) * 20570549208186979000813169950795420036329958158520110344934082493560503107563374713733 = (6859696846304829773323483336628093526924103336487837598632969614487002512723898509751 : Int) * 20570549208186979000813169950795420036329958158520110344934082493560503107563374713733 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G011082F00LogY ^ 2) * q11EdgeS001G011082F00LogH2)) = q11EdgeS001G011082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082F00LogY ^ 2) 1 4 q11EdgeS001G011082F00LogH2 q11EdgeS001G011082F00LogH1 q11EdgeS001G011082F00LogH2_exact hBridge32
theorem q11EdgeS001G011082F00LogH0_exact : hsum (q11EdgeS001G011082F00LogY ^ 2) 0 6 = q11EdgeS001G011082F00LogH0 := by
  have hBridge1 : q11EdgeS001G011082F00LogY = N3.frac (928071835) (35287810203) := rfl
  have hInt2 : (35287810203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35287810203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245229548922950901209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (928071835 : Int) * (928071835 : Int) * (1245229548922950901209 : Int) = (861317330920267225 : Int) * 35287810203 * 35287810203 := rfl
  have hBridge6 : (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogY) = N3.frac (861317330920267225) (1245229548922950901209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F00LogY ^ 2) = (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogY) := pow_two q11EdgeS001G011082F00LogY
  have hBridge8 : (q11EdgeS001G011082F00LogY ^ 2) = N3.frac (861317330920267225) (1245229548922950901209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F00LogH0 = N3.frac (25620964087386618141255882565149234463989141513798830460244800622449559181479548671321996898362814926814172) (25615055711608036690728328880055836682232008485513339757023789557858093480414952758429434738805234738603197) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082F00LogH1 = N3.frac (6859696846304829773323483336628093526924103336487837598632969614487002512723898509751) (20570549208186979000813169950795420036329958158520110344934082493560503107563374713733) := rfl
  have hInt19 : (1245229548922950901209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20570549208186979000813169950795420036329958158520110344934082493560503107563374713733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25615055711608036690728328880055836682232008485513339757023789557858093480414952758429434738805234738603197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (861317330920267225 : Int) * (6859696846304829773323483336628093526924103336487837598632969614487002512723898509751 : Int) * (25615055711608036690728328880055836682232008485513339757023789557858093480414952758429434738805234738603197 : Int) = (5908375778581450527553685093397781757133028285490703221011064591465701064595912892562159557580188210975 : Int) * 1245229548922950901209 * 20570549208186979000813169950795420036329958158520110344934082493560503107563374713733 := rfl
  have hBridge23 : ((q11EdgeS001G011082F00LogY ^ 2) * q11EdgeS001G011082F00LogH1) = N3.frac (5908375778581450527553685093397781757133028285490703221011064591465701064595912892562159557580188210975) (25615055711608036690728328880055836682232008485513339757023789557858093480414952758429434738805234738603197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25615055711608036690728328880055836682232008485513339757023789557858093480414952758429434738805234738603197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25615055711608036690728328880055836682232008485513339757023789557858093480414952758429434738805234738603197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25615055711608036690728328880055836682232008485513339757023789557858093480414952758429434738805234738603197 + (5908375778581450527553685093397781757133028285490703221011064591465701064595912892562159557580188210975 : Int) * 1) * (25615055711608036690728328880055836682232008485513339757023789557858093480414952758429434738805234738603197 : Int) = (25620964087386618141255882565149234463989141513798830460244800622449559181479548671321996898362814926814172 : Int) * 1 * 25615055711608036690728328880055836682232008485513339757023789557858093480414952758429434738805234738603197 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G011082F00LogY ^ 2) * q11EdgeS001G011082F00LogH1)) = N3.frac (25620964087386618141255882565149234463989141513798830460244800622449559181479548671321996898362814926814172) (25615055711608036690728328880055836682232008485513339757023789557858093480414952758429434738805234738603197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25615055711608036690728328880055836682232008485513339757023789557858093480414952758429434738805234738603197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25615055711608036690728328880055836682232008485513339757023789557858093480414952758429434738805234738603197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25620964087386618141255882565149234463989141513798830460244800622449559181479548671321996898362814926814172 : Int) * 25615055711608036690728328880055836682232008485513339757023789557858093480414952758429434738805234738603197 = (25620964087386618141255882565149234463989141513798830460244800622449559181479548671321996898362814926814172 : Int) * 25615055711608036690728328880055836682232008485513339757023789557858093480414952758429434738805234738603197 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G011082F00LogY ^ 2) * q11EdgeS001G011082F00LogH1)) = q11EdgeS001G011082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082F00LogY ^ 2) 0 5 q11EdgeS001G011082F00LogH1 q11EdgeS001G011082F00LogH0 q11EdgeS001G011082F00LogH1_exact hBridge32
theorem q11EdgeS001G011082F00LogP0_exact : (q11EdgeS001G011082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G011082F00LogP0 := by
  have hBridge1 : q11EdgeS001G011082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G011082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G011082F00LogP1_exact : (q11EdgeS001G011082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G011082F00LogP1 := by
  have hBridge1 : q11EdgeS001G011082F00LogP1 = N3.frac (861317330920267225) (1245229548922950901209) := rfl
  have hBridge2 : q11EdgeS001G011082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G011082F00LogY = N3.frac (928071835) (35287810203) := rfl
  have hInt4 : (35287810203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35287810203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245229548922950901209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (928071835 : Int) * (928071835 : Int) * (1245229548922950901209 : Int) = (861317330920267225 : Int) * 35287810203 * 35287810203 := rfl
  have hBridge8 : (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogY) = N3.frac (861317330920267225) (1245229548922950901209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F00LogY ^ 2) = (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogY) := pow_two q11EdgeS001G011082F00LogY
  have hBridge10 : (q11EdgeS001G011082F00LogY ^ 2) = N3.frac (861317330920267225) (1245229548922950901209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245229548922950901209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1245229548922950901209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (861317330920267225 : Int) * (1245229548922950901209 : Int) = (861317330920267225 : Int) * 1 * 1245229548922950901209 := rfl
  have hBridge15 : (q11EdgeS001G011082F00LogP0 * (q11EdgeS001G011082F00LogY ^ 2)) = N3.frac (861317330920267225) (1245229548922950901209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1245229548922950901209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1245229548922950901209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (861317330920267225 : Int) * 1245229548922950901209 = (861317330920267225 : Int) * 1245229548922950901209 := rfl
  have hBridge19 : (q11EdgeS001G011082F00LogP0 * (q11EdgeS001G011082F00LogY ^ 2)) = q11EdgeS001G011082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F00LogY ^ 2) 0 q11EdgeS001G011082F00LogP0 q11EdgeS001G011082F00LogP1 q11EdgeS001G011082F00LogP0_exact hBridge19
theorem q11EdgeS001G011082F00LogP2_exact : (q11EdgeS001G011082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G011082F00LogP2 := by
  have hBridge1 : q11EdgeS001G011082F00LogP2 = N3.frac (741867544543613119093910265409200625) (1550596629510855771929189813106505277661681) := rfl
  have hBridge2 : q11EdgeS001G011082F00LogP1 = N3.frac (861317330920267225) (1245229548922950901209) := rfl
  have hBridge3 : q11EdgeS001G011082F00LogY = N3.frac (928071835) (35287810203) := rfl
  have hInt4 : (35287810203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35287810203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245229548922950901209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (928071835 : Int) * (928071835 : Int) * (1245229548922950901209 : Int) = (861317330920267225 : Int) * 35287810203 * 35287810203 := rfl
  have hBridge8 : (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogY) = N3.frac (861317330920267225) (1245229548922950901209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F00LogY ^ 2) = (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogY) := pow_two q11EdgeS001G011082F00LogY
  have hBridge10 : (q11EdgeS001G011082F00LogY ^ 2) = N3.frac (861317330920267225) (1245229548922950901209) := hBridge9.trans hBridge8
  have hInt11 : (1245229548922950901209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245229548922950901209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1550596629510855771929189813106505277661681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (861317330920267225 : Int) * (861317330920267225 : Int) * (1550596629510855771929189813106505277661681 : Int) = (741867544543613119093910265409200625 : Int) * 1245229548922950901209 * 1245229548922950901209 := rfl
  have hBridge15 : (q11EdgeS001G011082F00LogP1 * (q11EdgeS001G011082F00LogY ^ 2)) = N3.frac (741867544543613119093910265409200625) (1550596629510855771929189813106505277661681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1550596629510855771929189813106505277661681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1550596629510855771929189813106505277661681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (741867544543613119093910265409200625 : Int) * 1550596629510855771929189813106505277661681 = (741867544543613119093910265409200625 : Int) * 1550596629510855771929189813106505277661681 := rfl
  have hBridge19 : (q11EdgeS001G011082F00LogP1 * (q11EdgeS001G011082F00LogY ^ 2)) = q11EdgeS001G011082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F00LogY ^ 2) 1 q11EdgeS001G011082F00LogP1 q11EdgeS001G011082F00LogP2 q11EdgeS001G011082F00LogP1_exact hBridge19
theorem q11EdgeS001G011082F00LogP3_exact : (q11EdgeS001G011082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G011082F00LogP3 := by
  have hBridge1 : q11EdgeS001G011082F00LogP3 = N3.frac (638983373362677306825653545643991354106469798637015625) (1930848741527250950591258338531683145302140854468551255155872329) := rfl
  have hBridge2 : q11EdgeS001G011082F00LogP2 = N3.frac (741867544543613119093910265409200625) (1550596629510855771929189813106505277661681) := rfl
  have hBridge3 : q11EdgeS001G011082F00LogY = N3.frac (928071835) (35287810203) := rfl
  have hInt4 : (35287810203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35287810203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245229548922950901209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (928071835 : Int) * (928071835 : Int) * (1245229548922950901209 : Int) = (861317330920267225 : Int) * 35287810203 * 35287810203 := rfl
  have hBridge8 : (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogY) = N3.frac (861317330920267225) (1245229548922950901209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F00LogY ^ 2) = (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogY) := pow_two q11EdgeS001G011082F00LogY
  have hBridge10 : (q11EdgeS001G011082F00LogY ^ 2) = N3.frac (861317330920267225) (1245229548922950901209) := hBridge9.trans hBridge8
  have hInt11 : (1550596629510855771929189813106505277661681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245229548922950901209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1930848741527250950591258338531683145302140854468551255155872329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (741867544543613119093910265409200625 : Int) * (861317330920267225 : Int) * (1930848741527250950591258338531683145302140854468551255155872329 : Int) = (638983373362677306825653545643991354106469798637015625 : Int) * 1550596629510855771929189813106505277661681 * 1245229548922950901209 := rfl
  have hBridge15 : (q11EdgeS001G011082F00LogP2 * (q11EdgeS001G011082F00LogY ^ 2)) = N3.frac (638983373362677306825653545643991354106469798637015625) (1930848741527250950591258338531683145302140854468551255155872329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1930848741527250950591258338531683145302140854468551255155872329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1930848741527250950591258338531683145302140854468551255155872329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (638983373362677306825653545643991354106469798637015625 : Int) * 1930848741527250950591258338531683145302140854468551255155872329 = (638983373362677306825653545643991354106469798637015625 : Int) * 1930848741527250950591258338531683145302140854468551255155872329 := rfl
  have hBridge19 : (q11EdgeS001G011082F00LogP2 * (q11EdgeS001G011082F00LogY ^ 2)) = q11EdgeS001G011082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F00LogY ^ 2) 2 q11EdgeS001G011082F00LogP2 q11EdgeS001G011082F00LogP3 q11EdgeS001G011082F00LogP2_exact hBridge19
theorem q11EdgeS001G011082F00LogP4_exact : (q11EdgeS001G011082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G011082F00LogP4 := by
  have hBridge1 : q11EdgeS001G011082F00LogP4 = N3.frac (550367453647169795392272651162033510923275864055225253431276401500390625) (2404349907450426116978162721521542601648956148398454455901386265481097765819095745761) := rfl
  have hBridge2 : q11EdgeS001G011082F00LogP3 = N3.frac (638983373362677306825653545643991354106469798637015625) (1930848741527250950591258338531683145302140854468551255155872329) := rfl
  have hBridge3 : q11EdgeS001G011082F00LogY = N3.frac (928071835) (35287810203) := rfl
  have hInt4 : (35287810203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35287810203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245229548922950901209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (928071835 : Int) * (928071835 : Int) * (1245229548922950901209 : Int) = (861317330920267225 : Int) * 35287810203 * 35287810203 := rfl
  have hBridge8 : (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogY) = N3.frac (861317330920267225) (1245229548922950901209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F00LogY ^ 2) = (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogY) := pow_two q11EdgeS001G011082F00LogY
  have hBridge10 : (q11EdgeS001G011082F00LogY ^ 2) = N3.frac (861317330920267225) (1245229548922950901209) := hBridge9.trans hBridge8
  have hInt11 : (1930848741527250950591258338531683145302140854468551255155872329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245229548922950901209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2404349907450426116978162721521542601648956148398454455901386265481097765819095745761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (638983373362677306825653545643991354106469798637015625 : Int) * (861317330920267225 : Int) * (2404349907450426116978162721521542601648956148398454455901386265481097765819095745761 : Int) = (550367453647169795392272651162033510923275864055225253431276401500390625 : Int) * 1930848741527250950591258338531683145302140854468551255155872329 * 1245229548922950901209 := rfl
  have hBridge15 : (q11EdgeS001G011082F00LogP3 * (q11EdgeS001G011082F00LogY ^ 2)) = N3.frac (550367453647169795392272651162033510923275864055225253431276401500390625) (2404349907450426116978162721521542601648956148398454455901386265481097765819095745761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2404349907450426116978162721521542601648956148398454455901386265481097765819095745761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2404349907450426116978162721521542601648956148398454455901386265481097765819095745761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (550367453647169795392272651162033510923275864055225253431276401500390625 : Int) * 2404349907450426116978162721521542601648956148398454455901386265481097765819095745761 = (550367453647169795392272651162033510923275864055225253431276401500390625 : Int) * 2404349907450426116978162721521542601648956148398454455901386265481097765819095745761 := rfl
  have hBridge19 : (q11EdgeS001G011082F00LogP3 * (q11EdgeS001G011082F00LogY ^ 2)) = q11EdgeS001G011082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F00LogY ^ 2) 3 q11EdgeS001G011082F00LogP3 q11EdgeS001G011082F00LogP4 q11EdgeS001G011082F00LogP3_exact hBridge19
theorem q11EdgeS001G011082F00LogP5_exact : (q11EdgeS001G011082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G011082F00LogP5 := by
  have hBridge1 : q11EdgeS001G011082F00LogP5 = N3.frac (474041026200764179522115659240368640127239406535859855157579719357446909298781566884765625) (2993967550707432859955259219746786105715429563241818932639144234035361575632916556180063800639572891525049) := rfl
  have hBridge2 : q11EdgeS001G011082F00LogP4 = N3.frac (550367453647169795392272651162033510923275864055225253431276401500390625) (2404349907450426116978162721521542601648956148398454455901386265481097765819095745761) := rfl
  have hBridge3 : q11EdgeS001G011082F00LogY = N3.frac (928071835) (35287810203) := rfl
  have hInt4 : (35287810203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35287810203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245229548922950901209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (928071835 : Int) * (928071835 : Int) * (1245229548922950901209 : Int) = (861317330920267225 : Int) * 35287810203 * 35287810203 := rfl
  have hBridge8 : (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogY) = N3.frac (861317330920267225) (1245229548922950901209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F00LogY ^ 2) = (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogY) := pow_two q11EdgeS001G011082F00LogY
  have hBridge10 : (q11EdgeS001G011082F00LogY ^ 2) = N3.frac (861317330920267225) (1245229548922950901209) := hBridge9.trans hBridge8
  have hInt11 : (2404349907450426116978162721521542601648956148398454455901386265481097765819095745761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245229548922950901209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2993967550707432859955259219746786105715429563241818932639144234035361575632916556180063800639572891525049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (550367453647169795392272651162033510923275864055225253431276401500390625 : Int) * (861317330920267225 : Int) * (2993967550707432859955259219746786105715429563241818932639144234035361575632916556180063800639572891525049 : Int) = (474041026200764179522115659240368640127239406535859855157579719357446909298781566884765625 : Int) * 2404349907450426116978162721521542601648956148398454455901386265481097765819095745761 * 1245229548922950901209 := rfl
  have hBridge15 : (q11EdgeS001G011082F00LogP4 * (q11EdgeS001G011082F00LogY ^ 2)) = N3.frac (474041026200764179522115659240368640127239406535859855157579719357446909298781566884765625) (2993967550707432859955259219746786105715429563241818932639144234035361575632916556180063800639572891525049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2993967550707432859955259219746786105715429563241818932639144234035361575632916556180063800639572891525049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2993967550707432859955259219746786105715429563241818932639144234035361575632916556180063800639572891525049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (474041026200764179522115659240368640127239406535859855157579719357446909298781566884765625 : Int) * 2993967550707432859955259219746786105715429563241818932639144234035361575632916556180063800639572891525049 = (474041026200764179522115659240368640127239406535859855157579719357446909298781566884765625 : Int) * 2993967550707432859955259219746786105715429563241818932639144234035361575632916556180063800639572891525049 := rfl
  have hBridge19 : (q11EdgeS001G011082F00LogP4 * (q11EdgeS001G011082F00LogY ^ 2)) = q11EdgeS001G011082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F00LogY ^ 2) 4 q11EdgeS001G011082F00LogP4 q11EdgeS001G011082F00LogP5 q11EdgeS001G011082F00LogP4_exact hBridge19
theorem q11EdgeS001G011082F00LogP6_exact : (q11EdgeS001G011082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G011082F00LogP6 := by
  have hBridge1 : q11EdgeS001G011082F00LogP6 = N3.frac (408299751433946666783558879936323349188304362335169615261915905033873313583335161747619154238976406494140625) (3728176862657368749558362302018689921157206976712862865278682065130356146435417474178388003173064025906201307769741972947884241) := rfl
  have hBridge2 : q11EdgeS001G011082F00LogP5 = N3.frac (474041026200764179522115659240368640127239406535859855157579719357446909298781566884765625) (2993967550707432859955259219746786105715429563241818932639144234035361575632916556180063800639572891525049) := rfl
  have hBridge3 : q11EdgeS001G011082F00LogY = N3.frac (928071835) (35287810203) := rfl
  have hInt4 : (35287810203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35287810203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245229548922950901209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (928071835 : Int) * (928071835 : Int) * (1245229548922950901209 : Int) = (861317330920267225 : Int) * 35287810203 * 35287810203 := rfl
  have hBridge8 : (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogY) = N3.frac (861317330920267225) (1245229548922950901209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F00LogY ^ 2) = (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogY) := pow_two q11EdgeS001G011082F00LogY
  have hBridge10 : (q11EdgeS001G011082F00LogY ^ 2) = N3.frac (861317330920267225) (1245229548922950901209) := hBridge9.trans hBridge8
  have hInt11 : (2993967550707432859955259219746786105715429563241818932639144234035361575632916556180063800639572891525049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245229548922950901209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3728176862657368749558362302018689921157206976712862865278682065130356146435417474178388003173064025906201307769741972947884241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (474041026200764179522115659240368640127239406535859855157579719357446909298781566884765625 : Int) * (861317330920267225 : Int) * (3728176862657368749558362302018689921157206976712862865278682065130356146435417474178388003173064025906201307769741972947884241 : Int) = (408299751433946666783558879936323349188304362335169615261915905033873313583335161747619154238976406494140625 : Int) * 2993967550707432859955259219746786105715429563241818932639144234035361575632916556180063800639572891525049 * 1245229548922950901209 := rfl
  have hBridge15 : (q11EdgeS001G011082F00LogP5 * (q11EdgeS001G011082F00LogY ^ 2)) = N3.frac (408299751433946666783558879936323349188304362335169615261915905033873313583335161747619154238976406494140625) (3728176862657368749558362302018689921157206976712862865278682065130356146435417474178388003173064025906201307769741972947884241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3728176862657368749558362302018689921157206976712862865278682065130356146435417474178388003173064025906201307769741972947884241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3728176862657368749558362302018689921157206976712862865278682065130356146435417474178388003173064025906201307769741972947884241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (408299751433946666783558879936323349188304362335169615261915905033873313583335161747619154238976406494140625 : Int) * 3728176862657368749558362302018689921157206976712862865278682065130356146435417474178388003173064025906201307769741972947884241 = (408299751433946666783558879936323349188304362335169615261915905033873313583335161747619154238976406494140625 : Int) * 3728176862657368749558362302018689921157206976712862865278682065130356146435417474178388003173064025906201307769741972947884241 := rfl
  have hBridge19 : (q11EdgeS001G011082F00LogP5 * (q11EdgeS001G011082F00LogY ^ 2)) = q11EdgeS001G011082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F00LogY ^ 2) 5 q11EdgeS001G011082F00LogP5 q11EdgeS001G011082F00LogP6 q11EdgeS001G011082F00LogP5_exact hBridge19
def q11EdgeS001G011082F00LogPositive : QI := ⟨((2344217957313 : Rat) / 1099511627776), ((2344217957315 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G011082F00LogPositive_exact : logPos q11EdgeS001G011082F00LogArgument q11EdgeS001G011082F00LogK = q11EdgeS001G011082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G011082F00LogArgument q11EdgeS001G011082F00LogK q11EdgeS001G011082F00LogDown q11EdgeS001G011082F00LogUp q11EdgeS001G011082F00LogY q11EdgeS001G011082F00LogH0 q11EdgeS001G011082F00LogP6 q11EdgeS001G011082F00LogPositive
    q11EdgeS001G011082F00LogDown_exact q11EdgeS001G011082F00LogUp_exact q11EdgeS001G011082F00LogY_exact q11EdgeS001G011082F00LogH0_exact q11EdgeS001G011082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082F00LogDown = N3.frac (18107941019) (17179869184) := rfl
  have hBridge5 : q11EdgeS001G011082F00LogUp = N3.frac (1158908225217) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G011082F00LogY = N3.frac (928071835) (35287810203) := rfl
  have hBridge7 : q11EdgeS001G011082F00LogH0 = N3.frac (25620964087386618141255882565149234463989141513798830460244800622449559181479548671321996898362814926814172) (25615055711608036690728328880055836682232008485513339757023789557858093480414952758429434738805234738603197) := rfl
  have hBridge8 : q11EdgeS001G011082F00LogP6 = N3.frac (408299751433946666783558879936323349188304362335169615261915905033873313583335161747619154238976406494140625) (3728176862657368749558362302018689921157206976712862865278682065130356146435417474178388003173064025906201307769741972947884241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt11 : (0 : Int) * 17179869184 < (18107941019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18107941018 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G011082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (35287810203 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35287810202 rfl
  have hInt15 : (0 : Int) * 35287810203 ≤ (928071835 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 928071835 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G011082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (35287810203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25615055711608036690728328880055836682232008485513339757023789557858093480414952758429434738805234738603197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (903899224290495502671881479354773916884968337848280208370509622073509689944314550622669201431534002438691933065018991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (928071835 : Int) * (25620964087386618141255882565149234463989141513798830460244800622449559181479548671321996898362814926814172 : Int) * (903899224290495502671881479354773916884968337848280208370509622073509689944314550622669201431534002438691933065018991 : Int) = (23778095155049999052799636136782557077839643984785958406093286662885904584496822750365617537327886144893819312045620 : Int) * 35287810203 * 25615055711608036690728328880055836682232008485513339757023789557858093480414952758429434738805234738603197 := rfl
  have hBridge21 : (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogH0) = N3.frac (23778095155049999052799636136782557077839643984785958406093286662885904584496822750365617537327886144893819312045620) (903899224290495502671881479354773916884968337848280208370509622073509689944314550622669201431534002438691933065018991) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (903899224290495502671881479354773916884968337848280208370509622073509689944314550622669201431534002438691933065018991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (903899224290495502671881479354773916884968337848280208370509622073509689944314550622669201431534002438691933065018991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (23778095155049999052799636136782557077839643984785958406093286662885904584496822750365617537327886144893819312045620 : Int) * (903899224290495502671881479354773916884968337848280208370509622073509689944314550622669201431534002438691933065018991 : Int) = (47556190310099998105599272273565114155679287969571916812186573325771809168993645500731235074655772289787638624091240 : Int) * 1 * 903899224290495502671881479354773916884968337848280208370509622073509689944314550622669201431534002438691933065018991 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogH0)) = N3.frac (47556190310099998105599272273565114155679287969571916812186573325771809168993645500731235074655772289787638624091240) (903899224290495502671881479354773916884968337848280208370509622073509689944314550622669201431534002438691933065018991) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (35287810203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3728176862657368749558362302018689921157206976712862865278682065130356146435417474178388003173064025906201307769741972947884241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (131559197532669226653798928985145693696504553919830945618720891416300092149207486825876609220463245108145106829289043967667699506822710923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (928071835 : Int) * (408299751433946666783558879936323349188304362335169615261915905033873313583335161747619154238976406494140625 : Int) * (131559197532669226653798928985145693696504553919830945618720891416300092149207486825876609220463245108145106829289043967667699506822710923 : Int) = (378931499543346764333951037533048293834535390090905749872370299600472543294816288983134715355714862096723006591796875 : Int) * 35287810203 * 3728176862657368749558362302018689921157206976712862865278682065130356146435417474178388003173064025906201307769741972947884241 := rfl
  have hBridge31 : (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogP6) = N3.frac (378931499543346764333951037533048293834535390090905749872370299600472543294816288983134715355714862096723006591796875) (131559197532669226653798928985145693696504553919830945618720891416300092149207486825876609220463245108145106829289043967667699506822710923) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (35287810203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (35287810203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1245229548922950901209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (928071835 : Int) * (928071835 : Int) * (1245229548922950901209 : Int) = (861317330920267225 : Int) * 35287810203 * 35287810203 := rfl
  have hBridge36 : (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogY) = N3.frac (861317330920267225) (1245229548922950901209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G011082F00LogY ^ 2) = (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogY) := pow_two q11EdgeS001G011082F00LogY
  have hBridge38 : (q11EdgeS001G011082F00LogY ^ 2) = N3.frac (861317330920267225) (1245229548922950901209) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1245229548922950901209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1245229548922950901209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1245229548922950901209 - (861317330920267225 : Int) * 1) * (1245229548922950901209 : Int) = (1244368231592030633984 : Int) * 1 * 1245229548922950901209 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G011082F00LogY ^ 2)) = N3.frac (1244368231592030633984) (1245229548922950901209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (131559197532669226653798928985145693696504553919830945618720891416300092149207486825876609220463245108145106829289043967667699506822710923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1245229548922950901209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (131468198875453887614136560447380262163693937830740592865528030732258157917720211874030074307856621969496903672982842770467811153409998848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1244368231592030633984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (378931499543346764333951037533048293834535390090905749872370299600472543294816288983134715355714862096723006591796875 : Int) * 1245229548922950901209 * (131468198875453887614136560447380262163693937830740592865528030732258157917720211874030074307856621969496903672982842770467811153409998848 : Int) = (378931499543346764333951037533048293834535390090905749872370299600472543294816288983134715355714862096723006591796875 : Int) * 131559197532669226653798928985145693696504553919830945618720891416300092149207486825876609220463245108145106829289043967667699506822710923 * (1244368231592030633984 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogP6) / ((1 : Rat) - (q11EdgeS001G011082F00LogY ^ 2))) = N3.frac (378931499543346764333951037533048293834535390090905749872370299600472543294816288983134715355714862096723006591796875) (131468198875453887614136560447380262163693937830740592865528030732258157917720211874030074307856621969496903672982842770467811153409998848) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (131468198875453887614136560447380262163693937830740592865528030732258157917720211874030074307856621969496903672982842770467811153409998848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (65734099437726943807068280223690131081846968915370296432764015366129078958860105937015037153928310984748451836491421385233905576704999424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (378931499543346764333951037533048293834535390090905749872370299600472543294816288983134715355714862096723006591796875 : Int) * (65734099437726943807068280223690131081846968915370296432764015366129078958860105937015037153928310984748451836491421385233905576704999424 : Int) = (378931499543346764333951037533048293834535390090905749872370299600472543294816288983134715355714862096723006591796875 : Int) * 1 * 131468198875453887614136560447380262163693937830740592865528030732258157917720211874030074307856621969496903672982842770467811153409998848 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogP6) / ((1 : Rat) - (q11EdgeS001G011082F00LogY ^ 2)))) = N3.frac (378931499543346764333951037533048293834535390090905749872370299600472543294816288983134715355714862096723006591796875) (65734099437726943807068280223690131081846968915370296432764015366129078958860105937015037153928310984748451836491421385233905576704999424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G011082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G011082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G011082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G011082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1158908225217 : Int) * 17179869184 - (18107941019 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge70 : (q11EdgeS001G011082F00LogUp - q11EdgeS001G011082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1158908225216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (18107941019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 17179869184 * (1158908225216 : Int) = (1 : Int) * 1099511627776 * (18107941019 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G011082F00LogUp - q11EdgeS001G011082F00LogDown) / q11EdgeS001G011082F00LogDown) = N3.frac (1) (1158908225216) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (903899224290495502671881479354773916884968337848280208370509622073509689944314550622669201431534002438691933065018991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (65734099437726943807068280223690131081846968915370296432764015366129078958860105937015037153928310984748451836491421385233905576704999424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (723075093814996381877751082460591441900316658069073260760404169027419868547461165307165408693211420832232970201405635237572961343754993664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((47556190310099998105599272273565114155679287969571916812186573325771809168993645500731235074655772289787638624091240 : Int) * 65734099437726943807068280223690131081846968915370296432764015366129078958860105937015037153928310984748451836491421385233905576704999424 - (378931499543346764333951037533048293834535390090905749872370299600472543294816288983134715355714862096723006591796875 : Int) * 903899224290495502671881479354773916884968337848280208370509622073509689944314550622669201431534002438691933065018991) * (723075093814996381877751082460591441900316658069073260760404169027419868547461165307165408693211420832232970201405635237572961343754993664 : Int) = (38042622281207055579709010193419496148487348310261566420317838103620779846957820436807664526345475593699440925125868537128272674457827335 : Int) * 903899224290495502671881479354773916884968337848280208370509622073509689944314550622669201431534002438691933065018991 * 65734099437726943807068280223690131081846968915370296432764015366129078958860105937015037153928310984748451836491421385233905576704999424 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogP6) / ((1 : Rat) - (q11EdgeS001G011082F00LogY ^ 2))))) = N3.frac (38042622281207055579709010193419496148487348310261566420317838103620779846957820436807664526345475593699440925125868537128272674457827335) (723075093814996381877751082460591441900316658069073260760404169027419868547461165307165408693211420832232970201405635237572961343754993664) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G011082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (723075093814996381877751082460591441900316658069073260760404169027419868547461165307165408693211420832232970201405635237572961343754993664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (344789072902200880946040669660850258779676751169716482525064548982343611024599630979139999720197401443592534161284272784029465362432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((38042622281207055579709010193419496148487348310261566420317838103620779846957820436807664526345475593699440925125868537128272674457827335 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 723075093814996381877751082460591441900316658069073260760404169027419868547461165307165408693211420832232970201405635237572961343754993664) * (344789072902200880946040669660850258779676751169716482525064548982343611024599630979139999720197401443592534161284272784029465362432000000000000000000000 : Int) = (735108857209279598436308464459303482729916580288006621774222423855398161368367284711017179816829100574695893342695037498278768047221599184791570970288307 : Int) * 723075093814996381877751082460591441900316658069073260760404169027419868547461165307165408693211420832232970201405635237572961343754993664 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogP6) / ((1 : Rat) - (q11EdgeS001G011082F00LogY ^ 2))))) + ((q11EdgeS001G011082F00LogK : Rat) * L2.lo)) = N3.frac (735108857209279598436308464459303482729916580288006621774222423855398161368367284711017179816829100574695893342695037498278768047221599184791570970288307) (344789072902200880946040669660850258779676751169716482525064548982343611024599630979139999720197401443592534161284272784029465362432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (903899224290495502671881479354773916884968337848280208370509622073509689944314550622669201431534002438691933065018991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (65734099437726943807068280223690131081846968915370296432764015366129078958860105937015037153928310984748451836491421385233905576704999424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (723075093814996381877751082460591441900316658069073260760404169027419868547461165307165408693211420832232970201405635237572961343754993664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((47556190310099998105599272273565114155679287969571916812186573325771809168993645500731235074655772289787638624091240 : Int) * 65734099437726943807068280223690131081846968915370296432764015366129078958860105937015037153928310984748451836491421385233905576704999424 + (378931499543346764333951037533048293834535390090905749872370299600472543294816288983134715355714862096723006591796875 : Int) * 903899224290495502671881479354773916884968337848280208370509622073509689944314550622669201431534002438691933065018991) * (723075093814996381877751082460591441900316658069073260760404169027419868547461165307165408693211420832232970201405635237572961343754993664 : Int) = (38042622281207055588045503183373124963834271135988628884677616685620706344149967028018060478831433951328404662951595503256178819477358585 : Int) * 903899224290495502671881479354773916884968337848280208370509622073509689944314550622669201431534002438691933065018991 * 65734099437726943807068280223690131081846968915370296432764015366129078958860105937015037153928310984748451836491421385233905576704999424 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogP6) / ((1 : Rat) - (q11EdgeS001G011082F00LogY ^ 2))))) = N3.frac (38042622281207055588045503183373124963834271135988628884677616685620706344149967028018060478831433951328404662951595503256178819477358585) (723075093814996381877751082460591441900316658069073260760404169027419868547461165307165408693211420832232970201405635237572961343754993664) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (723075093814996381877751082460591441900316658069073260760404169027419868547461165307165408693211420832232970201405635237572961343754993664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1158908225216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (723075093814996381877751082460591441900316658069073260760404169027419868547461165307165408693211420832232970201405635237572961343754993664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((38042622281207055588045503183373124963834271135988628884677616685620706344149967028018060478831433951328404662951595503256178819477358585 : Int) * 1158908225216 + (1 : Int) * 723075093814996381877751082460591441900316658069073260760404169027419868547461165307165408693211420832232970201405635237572961343754993664) * (723075093814996381877751082460591441900316658069073260760404169027419868547461165307165408693211420832232970201405635237572961343754993664 : Int) = (38042622281830983417775271449239148252290551107246715506918412802462824888773741928665370827127000128245795275670800768931169863614416889 : Int) * 723075093814996381877751082460591441900316658069073260760404169027419868547461165307165408693211420832232970201405635237572961343754993664 * 1158908225216 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogP6) / ((1 : Rat) - (q11EdgeS001G011082F00LogY ^ 2))))) + ((q11EdgeS001G011082F00LogUp - q11EdgeS001G011082F00LogDown) / q11EdgeS001G011082F00LogDown)) = N3.frac (38042622281830983417775271449239148252290551107246715506918412802462824888773741928665370827127000128245795275670800768931169863614416889) (723075093814996381877751082460591441900316658069073260760404169027419868547461165307165408693211420832232970201405635237572961343754993664) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G011082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (723075093814996381877751082460591441900316658069073260760404169027419868547461165307165408693211420832232970201405635237572961343754993664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (344789072902200880946040669660850258779676751169716482525064548982343611024599630979139999720197401443592534161284272784029465362432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((38042622281830983417775271449239148252290551107246715506918412802462824888773741928665370827127000128245795275670800768931169863614416889 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 723075093814996381877751082460591441900316658069073260760404169027419868547461165307165408693211420832232970201405635237572961343754993664) * (344789072902200880946040669660850258779676751169716482525064548982343611024599630979139999720197401443592534161284272784029465362432000000000000000000000 : Int) = (735108857209577110414570167253027848560069309343586247577359976437685599200292263920411618515799851397939916940710139166779475721134032074592939151531853 : Int) * 723075093814996381877751082460591441900316658069073260760404169027419868547461165307165408693211420832232970201405635237572961343754993664 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogP6) / ((1 : Rat) - (q11EdgeS001G011082F00LogY ^ 2))))) + ((q11EdgeS001G011082F00LogUp - q11EdgeS001G011082F00LogDown) / q11EdgeS001G011082F00LogDown)) + ((q11EdgeS001G011082F00LogK : Rat) * L2.hi)) = N3.frac (735108857209577110414570167253027848560069309343586247577359976437685599200292263920411618515799851397939916940710139166779475721134032074592939151531853) (344789072902200880946040669660850258779676751169716482525064548982343611024599630979139999720197401443592534161284272784029465362432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (344789072902200880946040669660850258779676751169716482525064548982343611024599630979139999720197401443592534161284272784029465362432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2344217957313 : Int) * 344789072902200880946040669660850258779676751169716482525064548982343611024599630979139999720197401443592534161284272784029465362432000000000000000000000 ≤ (735108857209279598436308464459303482729916580288006621774222423855398161368367284711017179816829100574695893342695037498278768047221599184791570970288307 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89774215696582410714809880295205619648599546987785071067873311167858840462572883570113930460770941546112843999614152696727103990798820825924161589215232 rfl
  have hInt114 : (735108857209279598436308464459303482729916580288006621774222423855398161368367284711017179816829100574695893342695037498278768047221599184791570970288307 : Int) * 1099511627776 < ((2344217957313 : Int)+1) * 344789072902200880946040669660850258779676751169716482525064548982343611024599630979139999720197401443592534161284272784029465362432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 255014857205618470231230789365644639131077204181931411457191237814484770562026747409026069259426459897479690161670120087302361371633179174075838410784767 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogP6) / ((1 : Rat) - (q11EdgeS001G011082F00LogY ^ 2))))) + ((q11EdgeS001G011082F00LogK : Rat) * L2.lo))) = N3.frac (2344217957313) 1099511627776 := root129_rdn_cert (2344217957313 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (344789072902200880946040669660850258779676751169716482525064548982343611024599630979139999720197401443592534161284272784029465362432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2344217957315 : Int)-1) * 344789072902200880946040669660850258779676751169716482525064548982343611024599630979139999720197401443592534161284272784029465362432000000000000000000000 < (735108857209577110414570167253027848560069309343586247577359976437685599200292263920411618515799851397939916940710139166779475721134032074592939151531853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72103022295764295418173442018896027457968337806810356326461718281753419474210097738151824218501983219861028001676519864091335778228779096908015943548927 rfl
  have hInt118 : (735108857209577110414570167253027848560069309343586247577359976437685599200292263920411618515799851397939916940710139166779475721134032074592939151531853 : Int) * 1099511627776 ≤ (2344217957315 : Int) * 344789072902200880946040669660850258779676751169716482525064548982343611024599630979139999720197401443592534161284272784029465362432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 272686050606436585527867227641954231321708413362906126198602830700590191550389533240988175501695418223731506159607752919938129584203220903091984056451072 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogP6) / ((1 : Rat) - (q11EdgeS001G011082F00LogY ^ 2))))) + ((q11EdgeS001G011082F00LogUp - q11EdgeS001G011082F00LogDown) / q11EdgeS001G011082F00LogDown)) + ((q11EdgeS001G011082F00LogK : Rat) * L2.hi))) = N3.frac (2344217957315) 1099511627776 := root129_rup_cert (2344217957315 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G011082F00LogPositive.lo = N3.frac (2344217957313) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G011082F00LogPositive.hi = N3.frac (2344217957315) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2344217957313 : Int) * 1099511627776 = (2344217957313 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogP6) / ((1 : Rat) - (q11EdgeS001G011082F00LogY ^ 2))))) + ((q11EdgeS001G011082F00LogK : Rat) * L2.lo))) = q11EdgeS001G011082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2344217957315 : Int) * 1099511627776 = (2344217957315 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G011082F00LogY * q11EdgeS001G011082F00LogP6) / ((1 : Rat) - (q11EdgeS001G011082F00LogY ^ 2))))) + ((q11EdgeS001G011082F00LogUp - q11EdgeS001G011082F00LogDown) / q11EdgeS001G011082F00LogDown)) + ((q11EdgeS001G011082F00LogK : Rat) * L2.hi))) = q11EdgeS001G011082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G011082F00LogValue : QI := ⟨((2344217957313 : Rat) / 1099511627776), ((2344217957315 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G011082F00LogValue_exact : logI q11EdgeS001G011082F00LogArgument = q11EdgeS001G011082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G011082F00LogArgument q11EdgeS001G011082F00LogK q11EdgeS001G011082F00LogPositive q11EdgeS001G011082F00LogValue q11EdgeS001G011082F00LogK_exact q11EdgeS001G011082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082F00LogArgument = N3.frac (211463191824406808643982738946865159131406841) (25078154723405459334410359353144696025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25078154723405459334410359353144696025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25078154723405459334410359353144696024999999 rfl
  have hInt7 : (0 : Int) * 25078154723405459334410359353144696025000000 < (211463191824406808643982738946865159131406841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211463191824406808643982738946865159131406840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G011082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G011082F00LogPositive.lo = N3.frac (2344217957313) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G011082F00LogPositive.hi = N3.frac (2344217957315) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G011082F00LogValue.lo = N3.frac (2344217957313) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G011082F00LogValue.hi = N3.frac (2344217957315) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2344217957313 : Int) * 1099511627776 = (2344217957313 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G011082F00LogPositive.lo = q11EdgeS001G011082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2344217957315 : Int) * 1099511627776 = (2344217957315 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G011082F00LogPositive.hi = q11EdgeS001G011082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G011082F00AtanMagnitude : Rat := ((14534731718923329007029 : Rat) / 452510423450000000000)
def q11EdgeS001G011082F00AtanReduced : Rat := ((452510423450000000000 : Rat) / 14534731718923329007029)
def q11EdgeS001G011082F00AtanRatio : Rat := ((452510423450000000000 : Rat) / 14534731718923329007029)
def q11EdgeS001G011082F00AtanDown : Rat := ((4278892809 : Rat) / 137438953472)
def q11EdgeS001G011082F00AtanUp : Rat := ((34231142473 : Rat) / 1099511627776)
def q11EdgeS001G011082F00AtanIndex : Nat := 0
theorem q11EdgeS001G011082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G011082F00AtanArgument = q11EdgeS001G011082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G011082F00AtanArgument = N3.frac (14534731718923329007029) (452510423450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt5 : (0 : Int) * 452510423450000000000 ≤ (14534731718923329007029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14534731718923329007029 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G011082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G011082F00AtanMagnitude = N3.frac (14534731718923329007029) (452510423450000000000) := rfl
  have hInt8 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14534731718923329007029 : Int) * 452510423450000000000 = (14534731718923329007029 : Int) * 452510423450000000000 := rfl
  have hBridge11 : q11EdgeS001G011082F00AtanArgument = q11EdgeS001G011082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G011082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G011082F00AtanMagnitude = q11EdgeS001G011082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G011082F00AtanMagnitude = N3.frac (14534731718923329007029) (452510423450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt5 : (1 : Int) * 452510423450000000000 < (14534731718923329007029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14082221295473329007028 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G011082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14534731718923329007029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14534731718923329007029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 452510423450000000000 * (14534731718923329007029 : Int) = (452510423450000000000 : Int) * 1 * (14534731718923329007029 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G011082F00AtanMagnitude) = N3.frac (452510423450000000000) (14534731718923329007029) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G011082F00AtanReduced = N3.frac (452510423450000000000) (14534731718923329007029) := rfl
  have hInt14 : (14534731718923329007029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14534731718923329007029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (452510423450000000000 : Int) * 14534731718923329007029 = (452510423450000000000 : Int) * 14534731718923329007029 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G011082F00AtanMagnitude) = q11EdgeS001G011082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G011082F00AtanIndex_exact : atIdx q11EdgeS001G011082F00AtanReduced = q11EdgeS001G011082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G011082F00AtanReduced = N3.frac (452510423450000000000) (14534731718923329007029) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14534731718923329007029 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14534731718923329007028 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (452510423450000000000 : Int) * 8 < (1 : Int) * 14534731718923329007029 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10914648331323329007028 rfl
  have hBridge13 : q11EdgeS001G011082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G011082F00AtanIndex]
theorem q11EdgeS001G011082F00AtanRatio_exact : (q11EdgeS001G011082F00AtanReduced - (q11EdgeS001G011082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G011082F00AtanReduced * ((q11EdgeS001G011082F00AtanIndex : Rat) / 4)) = q11EdgeS001G011082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G011082F00AtanReduced = N3.frac (452510423450000000000) (14534731718923329007029) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G011082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G011082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G011082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G011082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14534731718923329007029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14534731718923329007029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((452510423450000000000 : Int) * 1 - (0 : Int) * 14534731718923329007029) * (14534731718923329007029 : Int) = (452510423450000000000 : Int) * 14534731718923329007029 * 1 := rfl
  have hBridge16 : (q11EdgeS001G011082F00AtanReduced - ((q11EdgeS001G011082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (452510423450000000000) (14534731718923329007029) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14534731718923329007029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (452510423450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14534731718923329007029 * 1 := rfl
  have hBridge22 : (q11EdgeS001G011082F00AtanReduced * ((q11EdgeS001G011082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G011082F00AtanReduced * ((q11EdgeS001G011082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14534731718923329007029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14534731718923329007029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (452510423450000000000 : Int) * 1 * (14534731718923329007029 : Int) = (452510423450000000000 : Int) * 14534731718923329007029 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G011082F00AtanReduced - ((q11EdgeS001G011082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G011082F00AtanReduced * ((q11EdgeS001G011082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (452510423450000000000) (14534731718923329007029) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G011082F00AtanRatio = N3.frac (452510423450000000000) (14534731718923329007029) := rfl
  have hInt35 : (14534731718923329007029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14534731718923329007029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (452510423450000000000 : Int) * 14534731718923329007029 = (452510423450000000000 : Int) * 14534731718923329007029 := rfl
  have hBridge38 : ((q11EdgeS001G011082F00AtanReduced - ((q11EdgeS001G011082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G011082F00AtanReduced * ((q11EdgeS001G011082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G011082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G011082F00AtanDown_exact : rdn q11EdgeS001G011082F00AtanRatio = q11EdgeS001G011082F00AtanDown := by
  have hBridge1 : q11EdgeS001G011082F00AtanRatio = N3.frac (452510423450000000000) (14534731718923329007029) := rfl
  have hInt2 : 0 < (14534731718923329007029 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (34231142472 : Int) * 14534731718923329007029 ≤ (452510423450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10354608063060011564312 rfl
  have hInt4 : (452510423450000000000 : Int) * 1099511627776 < ((34231142472 : Int)+1) * 14534731718923329007029 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4180123655863317442716 rfl
  have hBridge5 : (rdn q11EdgeS001G011082F00AtanRatio) = N3.frac (34231142472) 1099511627776 := root129_rdn_cert (34231142472 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G011082F00AtanDown = N3.frac (4278892809) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34231142472 : Int) * 137438953472 = (4278892809 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G011082F00AtanRatio) = q11EdgeS001G011082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G011082F00AtanUp_exact : rup q11EdgeS001G011082F00AtanRatio = q11EdgeS001G011082F00AtanUp := by
  have hBridge1 : q11EdgeS001G011082F00AtanRatio = N3.frac (452510423450000000000) (14534731718923329007029) := rfl
  have hInt2 : 0 < (14534731718923329007029 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((34231142473 : Int)-1) * 14534731718923329007029 < (452510423450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10354608063060011564311 rfl
  have hInt4 : (452510423450000000000 : Int) * 1099511627776 ≤ (34231142473 : Int) * 14534731718923329007029 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4180123655863317442717 rfl
  have hBridge5 : (rup q11EdgeS001G011082F00AtanRatio) = N3.frac (34231142473) 1099511627776 := root129_rup_cert (34231142473 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G011082F00AtanUp = N3.frac (34231142473) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34231142473 : Int) * 1099511627776 = (34231142473 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G011082F00AtanRatio) = q11EdgeS001G011082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G011082F00AtanH0 : Rat := ((925590457194496978833785738884421022338374147699324072419528653797632845989728392511570536066265911952944462257453 : Rat) / (385 * 2 ^ 370))
def q11EdgeS001G011082F00AtanH1 : Rat := ((48987692061989267021612214035469086160009185370920048471926509094520813874772430510079021481 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS001G011082F00AtanH2 : Rat := ((518619937674825723417245182796301814442973681890443324162399230499853 : Rat) / (385 * 2 ^ 222))
def q11EdgeS001G011082F00AtanH3 : Rat := ((3921974598588844096497486300566578950658166631 : Rat) / (77 * 2 ^ 148))
def q11EdgeS001G011082F00AtanH4 : Rat := ((207619344933226182208295 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G011082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G011082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G011082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G011082F00AtanP1 : Rat := ((18308923670911910481 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G011082F00AtanP2 : Rat := ((335216685987278467681835551265357651361 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G011082F00AtanP3 : Rat := ((6137456716957127665179174020954490766536313069359639814641 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G011082F00AtanP4 : Rat := ((112370226564293656191087869168834699520864460024151249100001352957826025152321 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G011082F00AtanP5 : Rat := ((2057377901048730486024174736317604423061910092047513555583510005385098474529767215649041141376401 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G011082F00AtanP6 : Rat := ((37668374952522163890362735243931065220518334377902713627286589360603235770277984834327530036590752482733012837958881 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G011082F00AtanH6_exact : hsum (-q11EdgeS001G011082F00AtanDown ^ 2) 6 0 = q11EdgeS001G011082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G011082F00AtanDown = N3.frac (4278892809) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4278892809 : Int) * (4278892809 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (18308923670911910481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanDown) = N3.frac (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F00AtanDown ^ 2) = (q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanDown) := pow_two q11EdgeS001G011082F00AtanDown
  have hBridge8 : (q11EdgeS001G011082F00AtanDown ^ 2) = N3.frac (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082F00AtanDown ^ 2)) = N3.frac (-18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G011082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G011082F00AtanH5_exact : hsum (-q11EdgeS001G011082F00AtanDown ^ 2) 5 1 = q11EdgeS001G011082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G011082F00AtanDown = N3.frac (4278892809) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4278892809 : Int) * (4278892809 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (18308923670911910481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanDown) = N3.frac (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F00AtanDown ^ 2) = (q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanDown) := pow_two q11EdgeS001G011082F00AtanDown
  have hBridge8 : (q11EdgeS001G011082F00AtanDown ^ 2) = N3.frac (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082F00AtanDown ^ 2)) = N3.frac (-18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-18308923670911910481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G011082F00AtanDown ^ 2)) * q11EdgeS001G011082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G011082F00AtanDown ^ 2)) * q11EdgeS001G011082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G011082F00AtanDown ^ 2)) * q11EdgeS001G011082F00AtanH6)) = q11EdgeS001G011082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082F00AtanDown ^ 2) 5 0 q11EdgeS001G011082F00AtanH6 q11EdgeS001G011082F00AtanH5 q11EdgeS001G011082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ac92d7f4df5d6559 : q11EdgeS001G011082F00AtanH4 = N3.frac (207619344933226182208295) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G011082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F00AtanH4_exact : hsum (-q11EdgeS001G011082F00AtanDown ^ 2) 4 2 = q11EdgeS001G011082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G011082F00AtanDown = N3.frac (4278892809) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4278892809 : Int) * (4278892809 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (18308923670911910481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanDown) = N3.frac (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F00AtanDown ^ 2) = (q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanDown) := pow_two q11EdgeS001G011082F00AtanDown
  have hBridge8 : (q11EdgeS001G011082F00AtanDown ^ 2) = N3.frac (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082F00AtanDown ^ 2)) = N3.frac (-18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082F00AtanH4 = N3.frac (207619344933226182208295) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ac92d7f4df5d6559
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-18308923670911910481 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-18308923670911910481 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G011082F00AtanDown ^ 2)) * q11EdgeS001G011082F00AtanH5) = N3.frac (-18308923670911910481) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-18308923670911910481 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207619344933226182208295 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G011082F00AtanDown ^ 2)) * q11EdgeS001G011082F00AtanH5)) = N3.frac (207619344933226182208295) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207619344933226182208295 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207619344933226182208295 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G011082F00AtanDown ^ 2)) * q11EdgeS001G011082F00AtanH5)) = q11EdgeS001G011082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082F00AtanDown ^ 2) 4 1 q11EdgeS001G011082F00AtanH5 q11EdgeS001G011082F00AtanH4 q11EdgeS001G011082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_02ab864085bb25f1 : q11EdgeS001G011082F00AtanH3 = N3.frac (3921974598588844096497486300566578950658166631) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G011082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F00AtanH3_exact : hsum (-q11EdgeS001G011082F00AtanDown ^ 2) 3 3 = q11EdgeS001G011082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G011082F00AtanDown = N3.frac (4278892809) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4278892809 : Int) * (4278892809 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (18308923670911910481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanDown) = N3.frac (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F00AtanDown ^ 2) = (q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanDown) := pow_two q11EdgeS001G011082F00AtanDown
  have hBridge8 : (q11EdgeS001G011082F00AtanDown ^ 2) = N3.frac (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082F00AtanDown ^ 2)) = N3.frac (-18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082F00AtanH3 = N3.frac (3921974598588844096497486300566578950658166631) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_02ab864085bb25f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082F00AtanH4 = N3.frac (207619344933226182208295) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ac92d7f4df5d6559
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-18308923670911910481 : Int) * (207619344933226182208295 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-422365193220796630400016488504667770626655 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082F00AtanDown ^ 2)) * q11EdgeS001G011082F00AtanH4) = N3.frac (-422365193220796630400016488504667770626655) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-422365193220796630400016488504667770626655 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3921974598588844096497486300566578950658166631 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G011082F00AtanDown ^ 2)) * q11EdgeS001G011082F00AtanH4)) = N3.frac (3921974598588844096497486300566578950658166631) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3921974598588844096497486300566578950658166631 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3921974598588844096497486300566578950658166631 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G011082F00AtanDown ^ 2)) * q11EdgeS001G011082F00AtanH4)) = q11EdgeS001G011082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082F00AtanDown ^ 2) 3 2 q11EdgeS001G011082F00AtanH4 q11EdgeS001G011082F00AtanH3 q11EdgeS001G011082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_49c2b5e8c497d58c : q11EdgeS001G011082F00AtanH2 = N3.frac (518619937674825723417245182796301814442973681890443324162399230499853) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G011082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F00AtanH2_exact : hsum (-q11EdgeS001G011082F00AtanDown ^ 2) 2 4 = q11EdgeS001G011082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G011082F00AtanDown = N3.frac (4278892809) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4278892809 : Int) * (4278892809 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (18308923670911910481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanDown) = N3.frac (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F00AtanDown ^ 2) = (q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanDown) := pow_two q11EdgeS001G011082F00AtanDown
  have hBridge8 : (q11EdgeS001G011082F00AtanDown ^ 2) = N3.frac (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082F00AtanDown ^ 2)) = N3.frac (-18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082F00AtanH2 = N3.frac (518619937674825723417245182796301814442973681890443324162399230499853) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_49c2b5e8c497d58c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082F00AtanH3 = N3.frac (3921974598588844096497486300566578950658166631) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_02ab864085bb25f1
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-18308923670911910481 : Int) * (3921974598588844096497486300566578950658166631 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-71807133564818526018971525765215204908269648692539219769053359511 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082F00AtanDown ^ 2)) * q11EdgeS001G011082F00AtanH3) = N3.frac (-71807133564818526018971525765215204908269648692539219769053359511) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-71807133564818526018971525765215204908269648692539219769053359511 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (518619937674825723417245182796301814442973681890443324162399230499853 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G011082F00AtanDown ^ 2)) * q11EdgeS001G011082F00AtanH3)) = N3.frac (518619937674825723417245182796301814442973681890443324162399230499853) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (518619937674825723417245182796301814442973681890443324162399230499853 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (518619937674825723417245182796301814442973681890443324162399230499853 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G011082F00AtanDown ^ 2)) * q11EdgeS001G011082F00AtanH3)) = q11EdgeS001G011082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082F00AtanDown ^ 2) 2 3 q11EdgeS001G011082F00AtanH3 q11EdgeS001G011082F00AtanH2 q11EdgeS001G011082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3716135196cbf75e : q11EdgeS001G011082F00AtanH1 = N3.frac (48987692061989267021612214035469086160009185370920048471926509094520813874772430510079021481) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G011082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F00AtanH1_exact : hsum (-q11EdgeS001G011082F00AtanDown ^ 2) 1 5 = q11EdgeS001G011082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G011082F00AtanDown = N3.frac (4278892809) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4278892809 : Int) * (4278892809 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (18308923670911910481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanDown) = N3.frac (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F00AtanDown ^ 2) = (q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanDown) := pow_two q11EdgeS001G011082F00AtanDown
  have hBridge8 : (q11EdgeS001G011082F00AtanDown ^ 2) = N3.frac (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082F00AtanDown ^ 2)) = N3.frac (-18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082F00AtanH1 = N3.frac (48987692061989267021612214035469086160009185370920048471926509094520813874772430510079021481) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3716135196cbf75e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082F00AtanH2 = N3.frac (518619937674825723417245182796301814442973681890443324162399230499853) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_49c2b5e8c497d58c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-18308923670911910481 : Int) * (518619937674825723417245182796301814442973681890443324162399230499853 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-9495372853101476407420113960525280097257617222180853001873489356328716927619660819659293 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082F00AtanDown ^ 2)) * q11EdgeS001G011082F00AtanH2) = N3.frac (-9495372853101476407420113960525280097257617222180853001873489356328716927619660819659293) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-9495372853101476407420113960525280097257617222180853001873489356328716927619660819659293 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48987692061989267021612214035469086160009185370920048471926509094520813874772430510079021481 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G011082F00AtanDown ^ 2)) * q11EdgeS001G011082F00AtanH2)) = N3.frac (48987692061989267021612214035469086160009185370920048471926509094520813874772430510079021481) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48987692061989267021612214035469086160009185370920048471926509094520813874772430510079021481 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48987692061989267021612214035469086160009185370920048471926509094520813874772430510079021481 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G011082F00AtanDown ^ 2)) * q11EdgeS001G011082F00AtanH2)) = q11EdgeS001G011082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082F00AtanDown ^ 2) 1 4 q11EdgeS001G011082F00AtanH2 q11EdgeS001G011082F00AtanH1 q11EdgeS001G011082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4b19cdc3ea530beb : q11EdgeS001G011082F00AtanH0 = N3.frac (925590457194496978833785738884421022338374147699324072419528653797632845989728392511570536066265911952944462257453) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G011082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F00AtanH0_exact : hsum (-q11EdgeS001G011082F00AtanDown ^ 2) 0 6 = q11EdgeS001G011082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G011082F00AtanDown = N3.frac (4278892809) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4278892809 : Int) * (4278892809 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (18308923670911910481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanDown) = N3.frac (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F00AtanDown ^ 2) = (q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanDown) := pow_two q11EdgeS001G011082F00AtanDown
  have hBridge8 : (q11EdgeS001G011082F00AtanDown ^ 2) = N3.frac (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082F00AtanDown ^ 2)) = N3.frac (-18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082F00AtanH0 = N3.frac (925590457194496978833785738884421022338374147699324072419528653797632845989728392511570536066265911952944462257453) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4b19cdc3ea530beb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082F00AtanH1 = N3.frac (48987692061989267021612214035469086160009185370920048471926509094520813874772430510079021481) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3716135196cbf75e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-18308923670911910481 : Int) * (48987692061989267021612214035469086160009185370920048471926509094520813874772430510079021481 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-298970638259032929363091593807207334214940382291953408113738819225240071454840239558157056945301530365582680787 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082F00AtanDown ^ 2)) * q11EdgeS001G011082F00AtanH1) = N3.frac (-298970638259032929363091593807207334214940382291953408113738819225240071454840239558157056945301530365582680787) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-298970638259032929363091593807207334214940382291953408113738819225240071454840239558157056945301530365582680787 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (925590457194496978833785738884421022338374147699324072419528653797632845989728392511570536066265911952944462257453 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G011082F00AtanDown ^ 2)) * q11EdgeS001G011082F00AtanH1)) = N3.frac (925590457194496978833785738884421022338374147699324072419528653797632845989728392511570536066265911952944462257453) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (925590457194496978833785738884421022338374147699324072419528653797632845989728392511570536066265911952944462257453 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (925590457194496978833785738884421022338374147699324072419528653797632845989728392511570536066265911952944462257453 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G011082F00AtanDown ^ 2)) * q11EdgeS001G011082F00AtanH1)) = q11EdgeS001G011082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082F00AtanDown ^ 2) 0 5 q11EdgeS001G011082F00AtanH1 q11EdgeS001G011082F00AtanH0 q11EdgeS001G011082F00AtanH1_exact hBridge33
theorem q11EdgeS001G011082F00AtanP0_exact : (q11EdgeS001G011082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G011082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G011082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G011082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_67b56f9eb071f1fb : q11EdgeS001G011082F00AtanP1 = N3.frac (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G011082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F00AtanP1_exact : (q11EdgeS001G011082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G011082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G011082F00AtanP1 = N3.frac (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_67b56f9eb071f1fb
  have hBridge2 : q11EdgeS001G011082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G011082F00AtanDown = N3.frac (4278892809) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4278892809 : Int) * (4278892809 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (18308923670911910481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanDown) = N3.frac (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F00AtanDown ^ 2) = (q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanDown) := pow_two q11EdgeS001G011082F00AtanDown
  have hBridge10 : (q11EdgeS001G011082F00AtanDown ^ 2) = N3.frac (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (18308923670911910481 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (18308923670911910481 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082F00AtanP0 * (q11EdgeS001G011082F00AtanDown ^ 2)) = N3.frac (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18308923670911910481 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (18308923670911910481 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082F00AtanP0 * (q11EdgeS001G011082F00AtanDown ^ 2)) = q11EdgeS001G011082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F00AtanDown ^ 2) 0 q11EdgeS001G011082F00AtanP0 q11EdgeS001G011082F00AtanP1 q11EdgeS001G011082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0ef9e4da6cd98a2c : q11EdgeS001G011082F00AtanP2 = N3.frac (335216685987278467681835551265357651361) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G011082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F00AtanP2_exact : (q11EdgeS001G011082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G011082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G011082F00AtanP2 = N3.frac (335216685987278467681835551265357651361) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_0ef9e4da6cd98a2c
  have hBridge2 : q11EdgeS001G011082F00AtanP1 = N3.frac (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_67b56f9eb071f1fb
  have hBridge3 : q11EdgeS001G011082F00AtanDown = N3.frac (4278892809) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4278892809 : Int) * (4278892809 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (18308923670911910481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanDown) = N3.frac (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F00AtanDown ^ 2) = (q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanDown) := pow_two q11EdgeS001G011082F00AtanDown
  have hBridge10 : (q11EdgeS001G011082F00AtanDown ^ 2) = N3.frac (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18308923670911910481 : Int) * (18308923670911910481 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (335216685987278467681835551265357651361 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082F00AtanP1 * (q11EdgeS001G011082F00AtanDown ^ 2)) = N3.frac (335216685987278467681835551265357651361) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (335216685987278467681835551265357651361 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (335216685987278467681835551265357651361 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082F00AtanP1 * (q11EdgeS001G011082F00AtanDown ^ 2)) = q11EdgeS001G011082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F00AtanDown ^ 2) 1 q11EdgeS001G011082F00AtanP1 q11EdgeS001G011082F00AtanP2 q11EdgeS001G011082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ecfd72201ae05aad : q11EdgeS001G011082F00AtanP3 = N3.frac (6137456716957127665179174020954490766536313069359639814641) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G011082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F00AtanP3_exact : (q11EdgeS001G011082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G011082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G011082F00AtanP3 = N3.frac (6137456716957127665179174020954490766536313069359639814641) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_ecfd72201ae05aad
  have hBridge2 : q11EdgeS001G011082F00AtanP2 = N3.frac (335216685987278467681835551265357651361) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_0ef9e4da6cd98a2c
  have hBridge3 : q11EdgeS001G011082F00AtanDown = N3.frac (4278892809) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4278892809 : Int) * (4278892809 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (18308923670911910481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanDown) = N3.frac (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F00AtanDown ^ 2) = (q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanDown) := pow_two q11EdgeS001G011082F00AtanDown
  have hBridge10 : (q11EdgeS001G011082F00AtanDown ^ 2) = N3.frac (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (335216685987278467681835551265357651361 : Int) * (18308923670911910481 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (6137456716957127665179174020954490766536313069359639814641 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082F00AtanP2 * (q11EdgeS001G011082F00AtanDown ^ 2)) = N3.frac (6137456716957127665179174020954490766536313069359639814641) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6137456716957127665179174020954490766536313069359639814641 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (6137456716957127665179174020954490766536313069359639814641 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082F00AtanP2 * (q11EdgeS001G011082F00AtanDown ^ 2)) = q11EdgeS001G011082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F00AtanDown ^ 2) 2 q11EdgeS001G011082F00AtanP2 q11EdgeS001G011082F00AtanP3 q11EdgeS001G011082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3e09399bf43a67d0 : q11EdgeS001G011082F00AtanP4 = N3.frac (112370226564293656191087869168834699520864460024151249100001352957826025152321) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G011082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F00AtanP4_exact : (q11EdgeS001G011082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G011082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G011082F00AtanP4 = N3.frac (112370226564293656191087869168834699520864460024151249100001352957826025152321) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3e09399bf43a67d0
  have hBridge2 : q11EdgeS001G011082F00AtanP3 = N3.frac (6137456716957127665179174020954490766536313069359639814641) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_ecfd72201ae05aad
  have hBridge3 : q11EdgeS001G011082F00AtanDown = N3.frac (4278892809) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4278892809 : Int) * (4278892809 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (18308923670911910481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanDown) = N3.frac (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F00AtanDown ^ 2) = (q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanDown) := pow_two q11EdgeS001G011082F00AtanDown
  have hBridge10 : (q11EdgeS001G011082F00AtanDown ^ 2) = N3.frac (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6137456716957127665179174020954490766536313069359639814641 : Int) * (18308923670911910481 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (112370226564293656191087869168834699520864460024151249100001352957826025152321 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082F00AtanP3 * (q11EdgeS001G011082F00AtanDown ^ 2)) = N3.frac (112370226564293656191087869168834699520864460024151249100001352957826025152321) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (112370226564293656191087869168834699520864460024151249100001352957826025152321 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (112370226564293656191087869168834699520864460024151249100001352957826025152321 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082F00AtanP3 * (q11EdgeS001G011082F00AtanDown ^ 2)) = q11EdgeS001G011082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F00AtanDown ^ 2) 3 q11EdgeS001G011082F00AtanP3 q11EdgeS001G011082F00AtanP4 q11EdgeS001G011082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f66bfc49ffe2c7c4 : q11EdgeS001G011082F00AtanP5 = N3.frac (2057377901048730486024174736317604423061910092047513555583510005385098474529767215649041141376401) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G011082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F00AtanP5_exact : (q11EdgeS001G011082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G011082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G011082F00AtanP5 = N3.frac (2057377901048730486024174736317604423061910092047513555583510005385098474529767215649041141376401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_f66bfc49ffe2c7c4
  have hBridge2 : q11EdgeS001G011082F00AtanP4 = N3.frac (112370226564293656191087869168834699520864460024151249100001352957826025152321) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3e09399bf43a67d0
  have hBridge3 : q11EdgeS001G011082F00AtanDown = N3.frac (4278892809) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4278892809 : Int) * (4278892809 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (18308923670911910481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanDown) = N3.frac (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F00AtanDown ^ 2) = (q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanDown) := pow_two q11EdgeS001G011082F00AtanDown
  have hBridge10 : (q11EdgeS001G011082F00AtanDown ^ 2) = N3.frac (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (112370226564293656191087869168834699520864460024151249100001352957826025152321 : Int) * (18308923670911910481 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (2057377901048730486024174736317604423061910092047513555583510005385098474529767215649041141376401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082F00AtanP4 * (q11EdgeS001G011082F00AtanDown ^ 2)) = N3.frac (2057377901048730486024174736317604423061910092047513555583510005385098474529767215649041141376401) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2057377901048730486024174736317604423061910092047513555583510005385098474529767215649041141376401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (2057377901048730486024174736317604423061910092047513555583510005385098474529767215649041141376401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082F00AtanP4 * (q11EdgeS001G011082F00AtanDown ^ 2)) = q11EdgeS001G011082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F00AtanDown ^ 2) 4 q11EdgeS001G011082F00AtanP4 q11EdgeS001G011082F00AtanP5 q11EdgeS001G011082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f23d342f4a3cce58 : q11EdgeS001G011082F00AtanP6 = N3.frac (37668374952522163890362735243931065220518334377902713627286589360603235770277984834327530036590752482733012837958881) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G011082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F00AtanP6_exact : (q11EdgeS001G011082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G011082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G011082F00AtanP6 = N3.frac (37668374952522163890362735243931065220518334377902713627286589360603235770277984834327530036590752482733012837958881) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_f23d342f4a3cce58
  have hBridge2 : q11EdgeS001G011082F00AtanP5 = N3.frac (2057377901048730486024174736317604423061910092047513555583510005385098474529767215649041141376401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_f66bfc49ffe2c7c4
  have hBridge3 : q11EdgeS001G011082F00AtanDown = N3.frac (4278892809) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4278892809 : Int) * (4278892809 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (18308923670911910481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanDown) = N3.frac (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F00AtanDown ^ 2) = (q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanDown) := pow_two q11EdgeS001G011082F00AtanDown
  have hBridge10 : (q11EdgeS001G011082F00AtanDown ^ 2) = N3.frac (18308923670911910481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2057377901048730486024174736317604423061910092047513555583510005385098474529767215649041141376401 : Int) * (18308923670911910481 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (37668374952522163890362735243931065220518334377902713627286589360603235770277984834327530036590752482733012837958881 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082F00AtanP5 * (q11EdgeS001G011082F00AtanDown ^ 2)) = N3.frac (37668374952522163890362735243931065220518334377902713627286589360603235770277984834327530036590752482733012837958881) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37668374952522163890362735243931065220518334377902713627286589360603235770277984834327530036590752482733012837958881 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (37668374952522163890362735243931065220518334377902713627286589360603235770277984834327530036590752482733012837958881 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082F00AtanP5 * (q11EdgeS001G011082F00AtanDown ^ 2)) = q11EdgeS001G011082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F00AtanDown ^ 2) 5 q11EdgeS001G011082F00AtanP5 q11EdgeS001G011082F00AtanP6 q11EdgeS001G011082F00AtanP5_exact hBridge19
def q11EdgeS001G011082F00AtanSeries : QI := ⟨((972553065090322816747160111368785974138167668146855960570163299379099064490402338063607781814785071768314823658089268485053804660526350722718784919 : Rat) / (5005 * 2 ^ 481)), ((972553065118743346676732835482549377027404751069525437152778652641718886684666381893589559749566353858473365287797023580483014689050717168624444009 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS001G011082F00AtanShifted : QI := ⟨((972553065090322816747160111368785974138167668146855960570163299379099064490402338063607781814785071768314823658089268485053804660526350722718784919 : Rat) / (5005 * 2 ^ 481)), ((972553065118743346676732835482549377027404751069525437152778652641718886684666381893589559749566353858473365287797023580483014689050717168624444009 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS001G011082F00AtanPositive : QI := ⟨((917678733951147732595109636794338806952905370256245124164028590969489830510864797518030871809690820915343997841241936884162446486191619351079796483264985862296571 : Rat) / (95462799072265625 * 2 ^ 481)), ((917678733951689811187139518062975106354567930228508793181540582285388756831794608035518047435734341869040818330897155547415821500137213526834779055300744427809797 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS001G011082F00AtanValue : QI := ⟨((105805546061 : Rat) / 68719476736), ((846444368489 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_9c1ad80f8e9fa0f4 : q11EdgeS001G011082F00AtanSeries.lo = N3.frac (972553065090322816747160111368785974138167668146855960570163299379099064490402338063607781814785071768314823658089268485053804660526350722718784919) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G011082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fc1ee8083087c440 : q11EdgeS001G011082F00AtanSeries.hi = N3.frac (972553065118743346676732835482549377027404751069525437152778652641718886684666381893589559749566353858473365287797023580483014689050717168624444009) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G011082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F00AtanSeries_exact : atser q11EdgeS001G011082F00AtanRatio = q11EdgeS001G011082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G011082F00AtanRatio q11EdgeS001G011082F00AtanDown q11EdgeS001G011082F00AtanUp q11EdgeS001G011082F00AtanH0 q11EdgeS001G011082F00AtanP6 q11EdgeS001G011082F00AtanSeries
    q11EdgeS001G011082F00AtanDown_exact q11EdgeS001G011082F00AtanUp_exact q11EdgeS001G011082F00AtanH0_exact q11EdgeS001G011082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082F00AtanDown = N3.frac (4278892809) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G011082F00AtanUp = N3.frac (34231142473) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G011082F00AtanH0 = N3.frac (925590457194496978833785738884421022338374147699324072419528653797632845989728392511570536066265911952944462257453) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4b19cdc3ea530beb
  have hBridge7 : q11EdgeS001G011082F00AtanP6 = N3.frac (37668374952522163890362735243931065220518334377902713627286589360603235770277984834327530036590752482733012837958881) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_f23d342f4a3cce58
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (4278892809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4278892809 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G011082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (4278892809 : Int) * (925590457194496978833785738884421022338374147699324072419528653797632845989728392511570536066265911952944462257453 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (3960502351368555437104111004359300794612097505342141667636516387904141725927653306580888616070220358137281205929787548355477 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanH0) = N3.frac (3960502351368555437104111004359300794612097505342141667636516387904141725927653306580888616070220358137281205929787548355477) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4278892809 : Int) * (37668374952522163890362735243931065220518334377902713627286589360603235770277984834327530036590752482733012837958881 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (161178938711062803483592572236827495863785900222265409841382893397221093439574045238615124624299677674265185299246938148586729 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanP6) = N3.frac (161178938711062803483592572236827495863785900222265409841382893397221093439574045238615124624299677674265185299246938148586729) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (161178938711062803483592572236827495863785900222265409841382893397221093439574045238615124624299677674265185299246938148586729 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (161178938711062803483592572236827495863785900222265409841382893397221093439574045238615124624299677674265185299246938148586729 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanP6) / (13 : Rat)) = N3.frac (161178938711062803483592572236827495863785900222265409841382893397221093439574045238615124624299677674265185299246938148586729) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((3960502351368555437104111004359300794612097505342141667636516387904141725927653306580888616070220358137281205929787548355477 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (161178938711062803483592572236827495863785900222265409841382893397221093439574045238615124624299677674265185299246938148586729 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (972553065090322816747160111368785974138167668146855960570163299379099064490402338063607781814785071768314823658089268485053804660526350722718784919 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanH0) - ((q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanP6) / (13 : Rat))) = N3.frac (972553065090322816747160111368785974138167668146855960570163299379099064490402338063607781814785071768314823658089268485053804660526350722718784919) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((3960502351368555437104111004359300794612097505342141667636516387904141725927653306580888616070220358137281205929787548355477 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (161178938711062803483592572236827495863785900222265409841382893397221093439574045238615124624299677674265185299246938148586729 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (972553065090322816871267894176304332820533948769213132385278442550243430068267165979468023763257086602048469618800020294237997340946493097130566249 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanH0) + ((q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanP6) / (13 : Rat))) = N3.frac (972553065090322816871267894176304332820533948769213132385278442550243430068267165979468023763257086602048469618800020294237997340946493097130566249) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((34231142473 : Int) * 137438953472 - (4278892809 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G011082F00AtanUp - q11EdgeS001G011082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((972553065090322816871267894176304332820533948769213132385278442550243430068267165979468023763257086602048469618800020294237997340946493097130566249 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (972553065118743346676732835482549377027404751069525437152778652641718886684666381893589559749566353858473365287797023580483014689050717168624444009 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanH0) + ((q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G011082F00AtanUp - q11EdgeS001G011082F00AtanDown)) = N3.frac (972553065118743346676732835482549377027404751069525437152778652641718886684666381893589559749566353858473365287797023580483014689050717168624444009) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G011082F00AtanSeries.lo = N3.frac (972553065090322816747160111368785974138167668146855960570163299379099064490402338063607781814785071768314823658089268485053804660526350722718784919) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9c1ad80f8e9fa0f4
  have hBridge52 : q11EdgeS001G011082F00AtanSeries.hi = N3.frac (972553065118743346676732835482549377027404751069525437152778652641718886684666381893589559749566353858473365287797023580483014689050717168624444009) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fc1ee8083087c440
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (972553065090322816747160111368785974138167668146855960570163299379099064490402338063607781814785071768314823658089268485053804660526350722718784919 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (972553065090322816747160111368785974138167668146855960570163299379099064490402338063607781814785071768314823658089268485053804660526350722718784919 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanH0) - ((q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanP6) / (13 : Rat))) = q11EdgeS001G011082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (972553065118743346676732835482549377027404751069525437152778652641718886684666381893589559749566353858473365287797023580483014689050717168624444009 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (972553065118743346676732835482549377027404751069525437152778652641718886684666381893589559749566353858473365287797023580483014689050717168624444009 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanH0) + ((q11EdgeS001G011082F00AtanDown * q11EdgeS001G011082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G011082F00AtanUp - q11EdgeS001G011082F00AtanDown)) = q11EdgeS001G011082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_954265a8b9d5f56a : q11EdgeS001G011082F00AtanShifted.lo = N3.frac (972553065090322816747160111368785974138167668146855960570163299379099064490402338063607781814785071768314823658089268485053804660526350722718784919) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G011082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f111dc7cfe00de87 : q11EdgeS001G011082F00AtanShifted.hi = N3.frac (972553065118743346676732835482549377027404751069525437152778652641718886684666381893589559749566353858473365287797023580483014689050717168624444009) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G011082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F00AtanShifted_exact : atanS q11EdgeS001G011082F00AtanReduced = q11EdgeS001G011082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G011082F00AtanReduced q11EdgeS001G011082F00AtanRatio q11EdgeS001G011082F00AtanIndex q11EdgeS001G011082F00AtanSeries q11EdgeS001G011082F00AtanShifted
    q11EdgeS001G011082F00AtanIndex_exact q11EdgeS001G011082F00AtanRatio_exact q11EdgeS001G011082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082F00AtanSeries.lo = N3.frac (972553065090322816747160111368785974138167668146855960570163299379099064490402338063607781814785071768314823658089268485053804660526350722718784919) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9c1ad80f8e9fa0f4
  have hBridge5 : q11EdgeS001G011082F00AtanSeries.hi = N3.frac (972553065118743346676732835482549377027404751069525437152778652641718886684666381893589559749566353858473365287797023580483014689050717168624444009) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fc1ee8083087c440
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (972553065090322816747160111368785974138167668146855960570163299379099064490402338063607781814785071768314823658089268485053804660526350722718784919 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (972553065090322816747160111368785974138167668146855960570163299379099064490402338063607781814785071768314823658089268485053804660526350722718784919 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G011082F00AtanSeries.lo) = N3.frac (972553065090322816747160111368785974138167668146855960570163299379099064490402338063607781814785071768314823658089268485053804660526350722718784919) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (972553065118743346676732835482549377027404751069525437152778652641718886684666381893589559749566353858473365287797023580483014689050717168624444009 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (972553065118743346676732835482549377027404751069525437152778652641718886684666381893589559749566353858473365287797023580483014689050717168624444009 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G011082F00AtanSeries.hi) = N3.frac (972553065118743346676732835482549377027404751069525437152778652641718886684666381893589559749566353858473365287797023580483014689050717168624444009) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G011082F00AtanShifted.lo = N3.frac (972553065090322816747160111368785974138167668146855960570163299379099064490402338063607781814785071768314823658089268485053804660526350722718784919) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_954265a8b9d5f56a
  have hBridge17 : q11EdgeS001G011082F00AtanShifted.hi = N3.frac (972553065118743346676732835482549377027404751069525437152778652641718886684666381893589559749566353858473365287797023580483014689050717168624444009) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f111dc7cfe00de87
  have hInt18 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (972553065090322816747160111368785974138167668146855960570163299379099064490402338063607781814785071768314823658089268485053804660526350722718784919 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (972553065090322816747160111368785974138167668146855960570163299379099064490402338063607781814785071768314823658089268485053804660526350722718784919 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G011082F00AtanSeries.lo) = q11EdgeS001G011082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (972553065118743346676732835482549377027404751069525437152778652641718886684666381893589559749566353858473365287797023580483014689050717168624444009 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (972553065118743346676732835482549377027404751069525437152778652641718886684666381893589559749566353858473365287797023580483014689050717168624444009 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G011082F00AtanSeries.hi) = q11EdgeS001G011082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G011082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9191c58496677392 : q11EdgeS001G011082F00AtanPositive.lo = N3.frac (917678733951147732595109636794338806952905370256245124164028590969489830510864797518030871809690820915343997841241936884162446486191619351079796483264985862296571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G011082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d577531aa610037f : q11EdgeS001G011082F00AtanPositive.hi = N3.frac (917678733951689811187139518062975106354567930228508793181540582285388756831794608035518047435734341869040818330897155547415821500137213526834779055300744427809797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G011082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F00AtanPositive_exact : atanP q11EdgeS001G011082F00AtanMagnitude = q11EdgeS001G011082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G011082F00AtanMagnitude q11EdgeS001G011082F00AtanReduced q11EdgeS001G011082F00AtanShifted q11EdgeS001G011082F00AtanPositive
    q11EdgeS001G011082F00AtanReduced_exact q11EdgeS001G011082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082F00AtanMagnitude = N3.frac (14534731718923329007029) (452510423450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt7 : (1 : Int) * 452510423450000000000 < (14534731718923329007029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14082221295473329007028 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G011082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G011082F00AtanShifted.lo = N3.frac (972553065090322816747160111368785974138167668146855960570163299379099064490402338063607781814785071768314823658089268485053804660526350722718784919) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_954265a8b9d5f56a
  have hBridge24 : q11EdgeS001G011082F00AtanShifted.hi = N3.frac (972553065118743346676732835482549377027404751069525437152778652641718886684666381893589559749566353858473365287797023580483014689050717168624444009) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f111dc7cfe00de87
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (972553065118743346676732835482549377027404751069525437152778652641718886684666381893589559749566353858473365287797023580483014689050717168624444009 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (917678733951147732595109636794338806952905370256245124164028590969489830510864797518030871809690820915343997841241936884162446486191619351079796483264985862296571 : Int) * 100000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G011082F00AtanShifted.hi) = N3.frac (917678733951147732595109636794338806952905370256245124164028590969489830510864797518030871809690820915343997841241936884162446486191619351079796483264985862296571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (972553065090322816747160111368785974138167668146855960570163299379099064490402338063607781814785071768314823658089268485053804660526350722718784919 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (917678733951689811187139518062975106354567930228508793181540582285388756831794608035518047435734341869040818330897155547415821500137213526834779055300744427809797 : Int) * 200000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G011082F00AtanShifted.lo) = N3.frac (917678733951689811187139518062975106354567930228508793181540582285388756831794608035518047435734341869040818330897155547415821500137213526834779055300744427809797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G011082F00AtanPositive.lo = N3.frac (917678733951147732595109636794338806952905370256245124164028590969489830510864797518030871809690820915343997841241936884162446486191619351079796483264985862296571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9191c58496677392
  have hBridge46 : q11EdgeS001G011082F00AtanPositive.hi = N3.frac (917678733951689811187139518062975106354567930228508793181540582285388756831794608035518047435734341869040818330897155547415821500137213526834779055300744427809797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d577531aa610037f
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (917678733951147732595109636794338806952905370256245124164028590969489830510864797518030871809690820915343997841241936884162446486191619351079796483264985862296571 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (917678733951147732595109636794338806952905370256245124164028590969489830510864797518030871809690820915343997841241936884162446486191619351079796483264985862296571 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G011082F00AtanShifted.hi) = q11EdgeS001G011082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (917678733951689811187139518062975106354567930228508793181540582285388756831794608035518047435734341869040818330897155547415821500137213526834779055300744427809797 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (917678733951689811187139518062975106354567930228508793181540582285388756831794608035518047435734341869040818330897155547415821500137213526834779055300744427809797 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G011082F00AtanShifted.lo) = q11EdgeS001G011082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G011082F00AtanValue_exact : atanI q11EdgeS001G011082F00AtanArgument = q11EdgeS001G011082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G011082F00AtanArgument q11EdgeS001G011082F00AtanMagnitude q11EdgeS001G011082F00AtanPositive q11EdgeS001G011082F00AtanValue
    q11EdgeS001G011082F00AtanMagnitude_exact q11EdgeS001G011082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082F00AtanArgument = N3.frac (14534731718923329007029) (452510423450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt7 : (0 : Int) * 452510423450000000000 ≤ (14534731718923329007029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14534731718923329007029 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G011082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G011082F00AtanPositive.lo = N3.frac (917678733951147732595109636794338806952905370256245124164028590969489830510864797518030871809690820915343997841241936884162446486191619351079796483264985862296571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9191c58496677392
  have hBridge10 : q11EdgeS001G011082F00AtanPositive.hi = N3.frac (917678733951689811187139518062975106354567930228508793181540582285388756831794608035518047435734341869040818330897155547415821500137213526834779055300744427809797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d577531aa610037f
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1692888736976 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (917678733951147732595109636794338806952905370256245124164028590969489830510864797518030871809690820915343997841241936884162446486191619351079796483264985862296571 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 327717167936875885425742831104651593213235611796494396051680511322529887716305241012830445302771929079484480896520849897053245741861544432569748599329765873156096 rfl
  have hInt13 : (917678733951147732595109636794338806952905370256245124164028590969489830510864797518030871809690820915343997841241936884162446486191619351079796483264985862296571 : Int) * 1099511627776 < ((1692888736976 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 268304541289028240477001238380623574643809893881231609885898856617418596811012833354774079150687898940799553461032256319061451457953742888825451400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS001G011082F00AtanPositive.lo) = N3.frac (1692888736976) 1099511627776 := root129_rdn_cert (1692888736976 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1692888736978 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (917678733951689811187139518062975106354567930228508793181540582285388756831794608035518047435734341869040818330897155547415821500137213526834779055300744427809797 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 327717173816268733233308252462272581135038239029476611457305851198808343114556552441129503266867122435679287985900901190025501029912178632722627045711621990121471 rfl
  have hInt17 : (917678733951689811187139518062975106354567930228508793181540582285388756831794608035518047435734341869040818330897155547415821500137213526834779055300744427809797 : Int) * 1099511627776 ≤ (1692888736978 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 268304535409635392669435817023002586722007266648249394480273516741140141412761521926475021186592705584604746371652205026089196169903108688672572954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS001G011082F00AtanPositive.hi) = N3.frac (1692888736978) 1099511627776 := root129_rup_cert (1692888736978 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G011082F00AtanValue.lo = N3.frac (105805546061) (68719476736) := rfl
  have hBridge20 : q11EdgeS001G011082F00AtanValue.hi = N3.frac (846444368489) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1692888736976 : Int) * 68719476736 = (105805546061 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G011082F00AtanPositive.lo) = q11EdgeS001G011082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1692888736978 : Int) * 549755813888 = (846444368489 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G011082F00AtanPositive.hi) = q11EdgeS001G011082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G011082F00 : EV := ⟨⟨((45459817903 : Rat) / 137438953472), ((90919635807 : Rat) / 274877906944)⟩, ⟨((2344217957313 : Rat) / 2199023255552), ((2344217957315 : Rat) / 2199023255552)⟩, ⟨((105805546061 : Rat) / 68719476736), ((846444368489 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G011082F00AtU_exact : edge q11EdgeS001G011082F00U q11EdgeS001G011082Y = q11EdgeS001G011082F00 := by
  refine q11Edge082_exact q11EdgeS001G011082F00U q11EdgeS001G011082Y q11EdgeS001G011082F00LogArgument q11EdgeS001G011082F00AtanArgument q11EdgeS001G011082F00LogValue q11EdgeS001G011082F00AtanValue q11EdgeS001G011082F00
    q11EdgeS001G011082F00LogArgument_exact q11EdgeS001G011082F00AtanArgument_exact q11EdgeS001G011082F00LogValue_exact q11EdgeS001G011082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082F00U = N3.frac (14534731718923329007029) (5007809373708773605000) := rfl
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
  have hInt18 : (0 : Int) * 5007809373708773605000 ≤ (14534731718923329007029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14534731718923329007029 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G011082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001561874741754721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001561874741754720 rfl
  have hInt22 : (0 : Int) * 1001561874741754721 ≤ (90502084690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90502084690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G011082F00LogValue.lo = N3.frac (2344217957313) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G011082F00LogValue.hi = N3.frac (2344217957315) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2344217957313 : Int) * (2199023255552 : Int) = (2344217957313 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F00LogValue.lo) = N3.frac (2344217957313) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2344217957315 : Int) * (2199023255552 : Int) = (2344217957315 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F00LogValue.hi) = N3.frac (2344217957315) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G011082F00AtanValue.lo = N3.frac (105805546061) (68719476736) := rfl
  have hBridge37 : q11EdgeS001G011082F00AtanValue.hi = N3.frac (846444368489) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2344217957313 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (145194701761 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F00LogValue.lo) - (1 : Rat)) = N3.frac (145194701761) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11012289272156889529212427304960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14534731718923329007029 : Int) * (145194701761 : Int) * (11012289272156889529212427304960000 : Int) = (2110366037105219635200855927678069 : Int) * 5007809373708773605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F00LogValue.lo) - (1 : Rat))) = N3.frac (2110366037105219635200855927678069) (11012289272156889529212427304960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537709437117035621543575552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (90502084690000000 : Int) * (105805546061 : Int) * (537709437117035621543575552 : Int) = (74809550705346233641328125 : Int) * 1001561874741754721 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS001G011082Y * q11EdgeS001G011082F00AtanValue.lo) = N3.frac (74809550705346233641328125) (537709437117035621543575552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11012289272156889529212427304960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537709437117035621543575552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11012289272156889529212427304960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2110366037105219635200855927678069 : Int) * 537709437117035621543575552 + (74809550705346233641328125 : Int) * 11012289272156889529212427304960000) * (11012289272156889529212427304960000 : Int) = (3642465635550710500175255927678069 : Int) * 11012289272156889529212427304960000 * 537709437117035621543575552 := rfl
  have hBridge57 : ((q11EdgeS001G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082F00AtanValue.lo)) = N3.frac (3642465635550710500175255927678069) (11012289272156889529212427304960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2344217957315 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (145194701763 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F00LogValue.hi) - (1 : Rat)) = N3.frac (145194701763) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11012289272156889529212427304960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14534731718923329007029 : Int) * (145194701763 : Int) * (11012289272156889529212427304960000 : Int) = (2110366037134289098638702585692127 : Int) * 5007809373708773605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F00LogValue.hi) - (1 : Rat))) = N3.frac (2110366037134289098638702585692127) (11012289272156889529212427304960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4301675496936284972348604416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (90502084690000000 : Int) * (846444368489 : Int) * (4301675496936284972348604416 : Int) = (598476405643476916667265625 : Int) * 1001561874741754721 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G011082Y * q11EdgeS001G011082F00AtanValue.hi) = N3.frac (598476405643476916667265625) (4301675496936284972348604416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11012289272156889529212427304960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4301675496936284972348604416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11012289272156889529212427304960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2110366037134289098638702585692127 : Int) * 4301675496936284972348604416 + (598476405643476916667265625 : Int) * 11012289272156889529212427304960000) * (11012289272156889529212427304960000 : Int) = (3642465635581590005306902585692127 : Int) * 11012289272156889529212427304960000 * 4301675496936284972348604416 := rfl
  have hBridge77 : ((q11EdgeS001G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082F00AtanValue.hi)) = N3.frac (3642465635581590005306902585692127) (11012289272156889529212427304960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11012289272156889529212427304960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (363678543224 : Int) * 11012289272156889529212427304960000 ≤ (3642465635550710500175255927678069 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3203227881956024013853388695404544 rfl
  have hInt80 : (3642465635550710500175255927678069 : Int) * 1099511627776 < ((363678543224 : Int)+1) * 11012289272156889529212427304960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7809061390200865515359038609555455 rfl
  have hBridge81 : (rdn ((q11EdgeS001G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082F00AtanValue.lo))) = N3.frac (363678543224) 1099511627776 := root129_rdn_cert (363678543224 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11012289272156889529212427304960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((363678543228 : Int)-1) * 11012289272156889529212427304960000 < (3642465635581590005306902585692127 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4118735017699517550523413851799551 rfl
  have hInt84 : (3642465635581590005306902585692127 : Int) * 1099511627776 ≤ (363678543228 : Int) * 11012289272156889529212427304960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6893554254457371978689013453160448 rfl
  have hBridge85 : (rup ((q11EdgeS001G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082F00AtanValue.hi))) = N3.frac (363678543228) 1099511627776 := root129_rup_cert (363678543228 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G011082F00.g.lo = N3.frac (45459817903) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (363678543224 : Int) * 137438953472 = (45459817903 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082F00AtanValue.lo))) = q11EdgeS001G011082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G011082F00.g.hi = N3.frac (90919635807) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (363678543228 : Int) * 274877906944 = (90919635807 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082F00AtanValue.hi))) = q11EdgeS001G011082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G011082F00.l.lo = N3.frac (2344217957313) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2344217957313 : Int) * 2199023255552 = (2344217957313 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F00LogValue.lo) = q11EdgeS001G011082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G011082F00.l.hi = N3.frac (2344217957315) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2344217957315 : Int) * 2199023255552 = (2344217957315 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F00LogValue.hi) = q11EdgeS001G011082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G011082F00.a.lo = N3.frac (105805546061) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (105805546061 : Int) * 68719476736 = (105805546061 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS001G011082F00AtanValue.lo = q11EdgeS001G011082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G011082F00.a.hi = N3.frac (846444368489) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (846444368489 : Int) * 549755813888 = (846444368489 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G011082F00AtanValue.hi = q11EdgeS001G011082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G011082F00_exact : edge (q11EdgeS001G011082X + frequencyEdge 0) q11EdgeS001G011082Y = q11EdgeS001G011082F00 := by
  rw [q11EdgeS001G011082F00U_exact]
  exact q11EdgeS001G011082F00AtU_exact

end Li2Lean.P0.Q11Data
end
